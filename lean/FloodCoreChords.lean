/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodCoreChords.lean — formal verification of the replacement budget arithmetic
that makes the spectral trace cap REDUNDANT in the r = 8/9 internal-chord
emptiness chain, for the empty-skeleton t = 6 quotient of a putative
srg(99,14,1,2).

DESIGN. Mathlib-free (Lean 4 core only), ZERO sorries, ZERO axioms, matching
the style of FloodSpectrumCore.lean (namespace Flood); this file lives in the
fresh namespace FloodChords to avoid clashes.

SETTING. Cycle type = partition of 27 into r parts ≥ 3 (r = 8: (6,3⁷),
(5,4,3⁶), (4,4,4,3⁵); r = 9: (3⁹) only). A cycle of length ℓ carrying e
internal chords has diagonal p = ℓ + 2e; the entanglement pair-minimum law
forces e_ij ≥ ⌈√(p_i·p_j)⌉ between any two cycles; the total edge budget is
Σ chords + Σ_{i<j} e_ij ≤ 99. Each theorem below packages one chord variant's
minimum total together with the integer square certificates for the ceilings
it uses (⌈√n⌉ = k certified as (k−1)² < n ∧ k² ≥ n).

VERIFIED BY COMPUTATION (2026-08-05, exact integer arithmetic): every
internal-chord variant at r ∈ {8,9} exceeds the 99-edge budget by this
arithmetic alone (totals 100–108 > 99). The sub-budget cases — (6,3⁷) with
e6 = 0 (total 98) and e6 = 1 (exact fit 99), chordless (5,4,3⁶) (total 98) —
were closed by det3 triple minors / exact-fit accounting (FloodSpectrumCore
§3: bump_kills, S1_accounting, S2_accounting). The trace cap
r + 2Σe/ℓ ≤ θ₊ − 3 is therefore never needed in the chain.
-/

namespace FloodChords

/-! ## Pair-minimum ceilings used by the chord variants -/

/-- Ceiling certificates: ⌈√30⌉ = 6, ⌈√36⌉ = 6, ⌈√18⌉ = 5, ⌈√21⌉ = 5,
⌈√28⌉ = 6 (each as (k−1)² < n ∧ k² ≥ n). -/
theorem chord_ceilings :
    ((5:Nat)^2 < 30 ∧ (6:Nat)^2 ≥ 30) ∧ ((5:Nat)^2 < 36 ∧ (6:Nat)^2 ≥ 36) ∧
    ((4:Nat)^2 < 18 ∧ (5:Nat)^2 ≥ 18) ∧ ((4:Nat)^2 < 21 ∧ (5:Nat)^2 ≥ 21) ∧
    ((5:Nat)^2 < 28 ∧ (6:Nat)^2 ≥ 28) := by decide

/-! ## (6,3⁷): two or three chords in the 6-cycle die by budget -/

/-- KILL of (6,3⁷) with e6 = 2: p6 = 10, pairs (10,3) need ⌈√30⌉ = 6, so the
minimum total is 2 + 7·6 + 21·3 = 107 > 99. -/
theorem chord2_63_dead :
    ((5:Nat)^2 < 30 ∧ (6:Nat)^2 ≥ 30) ∧
    2 + 7 * 6 + 21 * 3 = 107 ∧ 107 > 99 := by decide

/-- KILL of (6,3⁷) with e6 = 3: p6 = 12, pairs (12,3) need ⌈√36⌉ = 6, so the
minimum total is 3 + 7·6 + 21·3 = 108 > 99. (e6 ≥ 3 only inflates further:
each extra chord adds 1 directly and p6 grows.) -/
theorem chord3_63_dead :
    ((5:Nat)^2 < 36 ∧ (6:Nat)^2 ≥ 36) ∧
    3 + 7 * 6 + 21 * 3 = 108 ∧ 108 > 99 := by decide

/-! ## (5,4,3⁶): any chord in the 5- or the 4-cycle dies by budget -/

/-- KILL of (5,4,3⁶) with a chord in the 4-cycle: p4 = 6, p5 = 5; the pair
(6,5) needs ⌈√30⌉ = 6, pairs (5,3) need ⌈√15⌉ = 4, pairs (6,3) need
⌈√18⌉ = 5; minimum total 1 + 6 + 6·4 + 6·5 + 15·3 = 106 > 99.
And with the chord in the 5-cycle instead: p5 = 7, p4 = 4; the pair (7,4)
needs ⌈√28⌉ = 6, pairs (7,3) need ⌈√21⌉ = 5, pairs (4,3) need ⌈√12⌉ = 4;
minimum total 1 + 6 + 6·5 + 6·4 + 15·3 = 106 > 99. -/
theorem chord_54_dead :
    -- chord in the 4-cycle:
    (((4:Nat)^2 < 18 ∧ (5:Nat)^2 ≥ 18) ∧ ((5:Nat)^2 < 30 ∧ (6:Nat)^2 ≥ 30) ∧
      1 + 6 + 6 * 4 + 6 * 5 + 15 * 3 = 106 ∧ 106 > 99) ∧
    -- chord in the 5-cycle (p5·p4 = 7·4 = 28):
    (((4:Nat)^2 < 21 ∧ (5:Nat)^2 ≥ 21) ∧ ((5:Nat)^2 < 28 ∧ (6:Nat)^2 ≥ 28) ∧
      1 + 6 + 30 + 24 + 45 = 106 ∧ 106 > 99) := by decide

/-! ## (6,3⁷) with e6 = 1: the exact fit is rigid -/

/-- KILL of any pair bump on the e6 = 1 exact fit: the minimum total is
1 + 7·5 + 21·3 = 99 exactly, so raising ANY single pair e_ij one unit above
its floor gives 1 + 35 + 63 + 1 = 100 > 99. -/
theorem bump_63_dead : 1 + 35 + 63 + 1 = 100 ∧ 100 > 99 := by decide

/-! ## Generic monotonicity (remark, not a theorem)

Adding an internal chord to a cycle raises its diagonal p = ℓ + 2e by 2 and
adds 1 to the chord count directly; since n ↦ ⌈√n⌉ is monotone, every pair
minimum ⌈√(p_i·p_j)⌉ is non-decreasing in each e, so the minimum totals
computed above are lower bounds for ALL higher chord counts as well. Hence
the four theorems above, together with the chordless kills already in
FloodSpectrumCore (kill_3x9: 108 > 99; kill_444_35: 102 > 99) and the det3 /
exact-fit closures of the two sub-budget cases, exhaust every internal-chord
variant at r ∈ {8,9} — with no appeal to the spectral trace cap. -/

end FloodChords
