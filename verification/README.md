# Verification

The archived [result](summary.txt) and [SHA-256 hashes](source-sha256.json)
cover **25 Lean modules**: 516 declarations, including 450 theorem
declarations with generated auxiliaries. The 37 historical modules are
outside this audit. Only `propext`, `Classical.choice` and `Quot.sound`
are used.

## Setup

Requires Git, Python 3 and Elan, with `lean` and `lake` on PATH.
Prepare a separate Mathlib workspace:

```sh
mkdir -p "$HOME/diehard99-mathlib"
cd "$HOME/diehard99-mathlib"
printf '%s\n' 'leanprover/lean4:v4.32.2' > lean-toolchain
cat > lakefile.toml <<'EOF'
name = "diehard99_mathlib"
version = "0.1.0"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "905b95818eb32af7874a58b427f50c1711a5e96c"
EOF
lake update
lake exe cache get
```

This pins Lean **4.32.2** and the Mathlib revision used in the archived
verification. From the repository root, run:

```sh
MATHLIB_PROJECT="$HOME/diehard99-mathlib" python3 scripts/check_lean_deductive.py
```

The runner checks the [module manifest](../lean/deductive-modules.txt)
and axiom dependencies. It does not run the historical enumerations.
New results go to `work/lean-formalization/logs/`; this archive is preserved.

## Supporting material

The two `agent-reports/nearstar-*.md` reports and `t6_cells.json` provide
historical context, not build dependencies. The historical provenance PDF
`t27-structure-2026-08-01.pdf` is not included. Remaining mathematical and
formalization gaps are listed in the [coverage ledger](../docs/LEAN-COVERAGE-2026-09-08.md).
