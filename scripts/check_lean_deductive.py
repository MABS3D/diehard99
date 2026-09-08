#!/usr/bin/env python3
"""Compile the explicitly listed deductive proofs, then audit axiom dependencies.

This is build orchestration only. It does not run mathematical scripts,
configuration enumerators, legacy Lean modules, or an external proof solver.
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import hashlib
import json


ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "lean"
BUILD = ROOT / "work" / "lean-formalization" / "build"
LOGS = ROOT / "work" / "lean-formalization" / "logs"


def fail(message: str) -> None:
    raise SystemExit(message)


def main() -> None:
    # Even a validation failure must invalidate a previous success marker.
    summary = LOGS / "summary.txt"
    summary.unlink(missing_ok=True)
    if len(sys.argv) != 1:
        fail("Usage: python3 scripts/check_lean_deductive.py")
    project = Path(os.environ.get("MATHLIB_PROJECT", str(Path.home() / "floodlean")))
    lake = os.environ.get("LAKE_BIN", "lake")
    lean = os.environ.get("LEAN_BIN", "lean")
    if not shutil.which(lake) or not shutil.which(lean):
        fail("Lean and Lake must be installed; no dependency installation is performed.")
    pin = ROOT / "lean-toolchain"
    project_pin = project / "lean-toolchain"
    if not project_pin.is_file() or pin.read_text().strip() != project_pin.read_text().strip():
        fail("MATHLIB_PROJECT must use the repository's pinned lean-toolchain.")
    if not (project / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        fail("MATHLIB_PROJECT must contain compiled Mathlib artifacts.")

    modules = [line.strip() for line in (SOURCE / "deductive-modules.txt").read_text().splitlines()
               if line.strip() and not line.lstrip().startswith("#")]
    if len(modules) != len(set(modules)):
        fail("Duplicate module in deductive-modules.txt")
    sources: dict[str, str] = {}
    for name in modules:
        if not re.fullmatch(r"Flood[A-Za-z0-9]+", name):
            fail(f"Invalid module name: {name}")
        path = SOURCE / f"{name}.lean"
        if not path.is_file():
            fail(f"Missing source: {path}")
        sources[name] = path.read_text()
    ordered: list[str] = []
    active: set[str] = set()

    def visit(name: str) -> None:
        if name in ordered:
            return
        if name in active:
            fail(f"Cyclic local import involving {name}")
        active.add(name)
        for line in sources[name].splitlines():
            if not re.match(r"\s*(?:(?:public|meta)\s+)*import\b", line):
                continue
            match = re.fullmatch(r"\s*import\s+([A-Za-z][A-Za-z0-9_.]*)\s*",
                                 line.split("--", 1)[0])
            if match is None:
                fail(f"Unsupported import syntax in {name}; use one plain module import per line.")
            dep = match.group(1)
            if dep.startswith("Flood"):
                if dep not in sources:
                    fail(f"Unlisted local import {dep} in {name}; inspect it before adding it.")
                visit(dep)
        active.remove(name)
        ordered.append(name)

    for name in modules:
        visit(name)
    BUILD.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(BUILD) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")

    def check(name: str, path: Path, source_root: Path, output: Path | None) -> str:
        command = [lake, "env", lean, "-R", str(source_root)]
        if output is not None:
            command += ["-o", str(output)]
        command.append(str(path))
        print(f"Checking {name}", flush=True)
        result = subprocess.run(command, cwd=project, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (LOGS / f"{name}.log").write_text(result.stdout)
        if result.returncode:
            print(result.stdout, end="")
            fail(f"FAILED: {name}; no successful suite result was written.")
        print(f"KERNEL-OK {name}", flush=True)
        return result.stdout

    for name in ordered:
        check(name, SOURCE / f"{name}.lean", SOURCE, BUILD / f"{name}.olean")

    # Attribute declarations by their actual imported module, so private
    # helpers and definitions are audited even when no theorem uses them.
    module_names = ", ".join("`" + name for name in ordered)
    audit_source = "\n".join("import " + name for name in ordered) + "\nimport Lean.Util.CollectAxioms\n"
    audit_source += f"""
open Lean Elab Command
run_cmd do
  let suite : List Name := [{module_names}]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let mut count : Nat := 0
  let mut declarations : Nat := 0
  for (name, info) in env.constants.toList do
    let ours := match env.getModuleIdxFor? name with
      | none => false
      | some idx => suite.contains moduleNames[idx.toNat]!
    if ours then
      declarations := declarations + 1
      if info.isTheorem then count := count + 1
      let axs ← Lean.collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Unexpected axiom {{ax}} in {{name}}"
  if count == 0 then throwError "Empty theorem audit"
  logInfo m!"AXIOM-AUDIT-OK: {{declarations}} declarations ({{count}} theorems including auxiliaries); only propext, Classical.choice, Quot.sound allowed"
"""
    audit = BUILD / "FloodDeductiveAudit.lean"
    audit.write_text(audit_source)
    result = check("FloodDeductiveAudit", audit, BUILD, None)
    for name, original in sources.items():
        if (SOURCE / f"{name}.lean").read_text() != original:
            fail(f"Source changed during verification: {name}; rerun the suite.")
    version = subprocess.check_output([lake, "env", lean, "--version"], cwd=project, env=env, text=True)
    index = {name: hashlib.sha256((SOURCE / f"{name}.lean").read_bytes()).hexdigest()
             for name in ordered}
    (LOGS / "source-sha256.json").write_text(json.dumps(index, indent=2) + "\n")
    summary.write_text(version + f"Verified {len(ordered)} source modules.\n" + result +
                       "Scope: statements in the listed modules, not unformalized graph bridges.\n")
    print(summary.read_text(), end="")


if __name__ == "__main__":
    main()
