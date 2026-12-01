# Verification

On 1 December 2026, Lean 4.32.2 compiled 73 of the 77 source files. The
deductive suite checked 44 modules and audited 7,153 declarations, including
6,142 theorems counted with generated auxiliaries. The audit allowed only
`propext`, `Classical.choice` and `Quot.sound`. [Audit result](summary.txt) ·
[SHA-256 hashes of the audited sources](source-sha256.json)

The cleanup reduced the 77-file working tree from 66,035 to 65,671 lines.
The before-and-after comparison matched 3,898 declaration types, including
2,977 theorems. It also checked 882 definition bodies.
[Compatibility check](consolidation-api.log)

`FloodT27DegreeMoments`, `FloodT27LocalFrame` and `FloodT27QuotientRows`
reproduced the same errors before and after the cleanup.
The historical `FloodPrism` proof exhausted the default stack. The retry with a
larger stack was stopped after its resident memory peaked at 21.6 GiB.
[Results and SHA-256 hashes for all 77 files](lean-deduplication-2026-12-01.log)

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
