/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodParityPort.lean — Round-11/12 arithmetic layer of the order-2
(involution) campaign, kernel-verified.

Three parts, in increasing order of substance:

PART 1 (commons dichotomy).  For an involution σ (σ ∘ σ = id), a
σ-invariant 2-set s is EITHER pointwise fixed OR a swapped pair
{z, σ z} with σ z ≠ z.  This extends
FloodLightTriangle.two_set_fixed, which derived "pointwise fixed"
from ONE fixed element using only injectivity; the dichotomy needs no
fixed element to start from.
Hypothesis audit: the fixed branch consumes σ² = id only through
injectivity, and the swapped branch uses invariance + cardinality
alone.  σ² = id proper is consumed by the companion lemma
`swap_pair_invariant`: σ sends σ z back to z, which is what makes a
swapped pair {z, σ z} genuinely σ-invariant (the converse direction
of the dichotomy).

PART 2 (orbit trichotomy).  The diagonal law gives every moved orbit
u the EXACT ℕ identity 2·w₂(u) + f_F(u) + δ(u) = 2 with δ ∈ {0, 1}
(w₂ = weight-2 partner count, f_F = fixed-neighbour count, δ =
cross-edge indicator).  The only solutions are
(f_F, δ, w₂) = (0,0,1) | (1,1,0) | (2,0,0), mutually exclusive.

PART 3 (Law-T sieve massacre, 17 → 0).  Round 11 left exactly 17
candidate fixed-subgraph degree sequences (f ∈ {9, 11, 13, 15}).
Round 12's light-triangle law imposes, with L = #{entries = 2},
T = (Σ entries)/6 (plain Nat division — exact here: all 17 sums are
divisible by 6), T_core = T − L/3, core = entries ≥ 4, n_c = #core:
  (T1) 3 ∣ L
  (T2) L/3 ≤ T
  (T3) ∀ d ∈ core, d + 1 ≤ n_c
  (T4) 3·T_core ≤ n_c·(n_c − 1)/2
  (T5) 2·n_c ≤ 3·T_core
`massacre`: the kernel decides that ALL 17 fail Law T.  Positive
controls: [2,2,2] (one isolated light triangle) and nine 4's (T = 6)
both PASS Law T — the test is not vacuously false; those two profiles
died at OTHER sieve stages, not at Law T.

Bar: no sorry, no native_decide; `decide` is kernel-checked; standard
axioms only (#print axioms at the end of the file).
-/

import Mathlib

namespace FloodParityPort

/-! ### Part 1: the commons dichotomy -/

/-- **Commons dichotomy.**  A σ-invariant 2-set under an involution is
either pointwise fixed or a swapped pair {z, σ z}. -/
theorem two_set_dichotomy {V : Type*} [DecidableEq V] {σ : V → V}
    (hσ : Function.Involutive σ) {s : Finset V} (hcard : s.card = 2)
    (hstab : ∀ y ∈ s, σ y ∈ s) :
    (∀ y ∈ s, σ y = y) ∨ (∃ z ∈ s, σ z ≠ z ∧ s = {z, σ z}) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  by_cases ha : σ a = a
  · -- a is fixed: injectivity forces b fixed as well (the slot a is taken)
    left
    have hbmem : σ b ∈ ({a, b} : Finset V) := hstab b (by simp)
    have hb : σ b = b := by
      rcases Finset.mem_insert.mp hbmem with h | h
      · exact absurd (hσ.injective (h.trans ha.symm)) (Ne.symm hab)
      · exact Finset.mem_singleton.mp h
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha
    · rw [Finset.mem_singleton.mp hy]; exact hb
  · -- a is moved: invariance leaves σ a only the slot b, so the pair swaps
    right
    have hamem : σ a ∈ ({a, b} : Finset V) := hstab a (by simp)
    have hb : σ a = b := by
      rcases Finset.mem_insert.mp hamem with h | h
      · exact absurd h ha
      · exact Finset.mem_singleton.mp h
    exact ⟨a, by simp, ha, by rw [hb]⟩

/-- Where σ² = id is genuinely consumed: a swapped pair {z, σ z} IS
σ-invariant, because σ sends σ z back to z. -/
theorem swap_pair_invariant {V : Type*} [DecidableEq V] {σ : V → V}
    (hσ : Function.Involutive σ) (z : V) :
    ∀ y ∈ ({z, σ z} : Finset V), σ y ∈ ({z, σ z} : Finset V) := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · simp
  · rw [Finset.mem_singleton.mp hy, hσ z]; simp

/-! ### Part 2: the orbit trichotomy -/

/-- **Orbit trichotomy.**  The diagonal law 2·w₂ + f_F + δ = 2 with
δ ≤ 1, in exact ℕ arithmetic, admits exactly three profiles. -/
theorem orbit_trichotomy (w₂ fF δ : ℕ) (hδ : δ ≤ 1)
    (h : 2 * w₂ + fF + δ = 2) :
    (fF = 0 ∧ δ = 0 ∧ w₂ = 1) ∨ (fF = 1 ∧ δ = 1 ∧ w₂ = 0) ∨
    (fF = 2 ∧ δ = 0 ∧ w₂ = 0) := by
  omega

/-- The three profiles of the trichotomy are pairwise exclusive. -/
theorem orbit_trichotomy_exclusive (w₂ fF δ : ℕ) :
    ¬((fF = 0 ∧ δ = 0 ∧ w₂ = 1) ∧ (fF = 1 ∧ δ = 1 ∧ w₂ = 0)) ∧
    ¬((fF = 0 ∧ δ = 0 ∧ w₂ = 1) ∧ (fF = 2 ∧ δ = 0 ∧ w₂ = 0)) ∧
    ¬((fF = 1 ∧ δ = 1 ∧ w₂ = 0) ∧ (fF = 2 ∧ δ = 0 ∧ w₂ = 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### Part 3: the Law-T sieve massacre (17 → 0) -/

/-- Law-T admissibility (T1–T5) of a candidate fixed-subgraph degree
sequence.  L = #{entries = 2}, T = (Σ entries)/6 (plain `Nat`
division — exact on every sequence we test), core = entries ≥ 4,
n_c = #core, T_core = T − L/3 (`Nat` subtraction — exact whenever T2
holds, and T2 is part of the conjunction). -/
def lawT_admissible (seq : List ℕ) : Bool :=
  let L : ℕ := (seq.filter (fun d => decide (d = 2))).length
  let T : ℕ := seq.sum / 6
  let Tc : ℕ := T - L / 3
  let core : List ℕ := seq.filter (fun d => decide (4 ≤ d))
  let n_c : ℕ := core.length
  decide (L % 3 = 0) &&                          -- T1
  decide (L / 3 ≤ T) &&                          -- T2
  core.all (fun d => decide (d + 1 ≤ n_c)) &&    -- T3
  decide (3 * Tc ≤ n_c * (n_c - 1) / 2) &&       -- T4
  decide (2 * n_c ≤ 3 * Tc)                      -- T5

/-- The 17 Round-11 survivors: candidate degree sequences of the
fixed subgraph, f ∈ {9, 11, 13, 15}. -/
def allSeventeen : List (List ℕ) :=
  [ -- f = 9
    [0,0,0,2,2,2,4,4,4],
    [0,0,2,2,2,2,2,2,6],
    [0,2,2,2,2,4,4,4,4],
    [2,2,2,2,2,2,2,4,6],
    -- f = 11
    [0,0,0,0,2,4,4,4,4,6,6],
    [0,0,2,2,2,2,2,2,4,6,8],
    [0,0,2,2,4,4,4,4,4,6,6],
    [0,2,2,2,2,2,4,4,6,6,6],
    [0,2,2,2,2,4,4,4,4,4,8],
    [2,2,2,2,2,2,2,2,2,2,10],
    [2,2,2,2,2,2,2,4,4,6,8],
    -- f = 13
    [0,2,2,2,2,2,2,4,4,4,6,6,6],
    [0,2,4,4,4,4,4,4,4,4,4,4,6],
    [2,2,2,2,2,2,2,2,2,6,6,6,6],
    [2,2,2,2,2,2,2,2,4,4,4,6,8],
    [2,2,2,2,4,4,4,4,4,4,4,6,6],
    -- f = 15
    [2,2,2,2,2,2,2,2,2,2,2,2,2,2,14] ]

/-- Sanity: the survivor list really has 17 entries. -/
theorem allSeventeen_length : allSeventeen.length = 17 := by decide

/-- **The massacre (Round 12).**  Law T kills every Round-11
survivor: 17 → 0, decided by the kernel. -/
theorem massacre :
    (allSeventeen.all (fun s => !lawT_admissible s)) = true := by decide

/-- The massacre in `Prop` form: no survivor is Law-T admissible. -/
theorem massacre_prop :
    ∀ s ∈ allSeventeen, lawT_admissible s = false := by decide

/-- Positive control: one isolated light triangle [2,2,2]
(L = 3, T = 1, T_core = 0, empty core) PASSES Law T. -/
theorem control_triangle : lawT_admissible [2, 2, 2] = true := by decide

/-- Positive control: nine 4's (L = 0, T = T_core = 6, n_c = 9;
T3: 5 ≤ 9, T4: 18 ≤ 36, T5: 18 ≥ 18) PASSES Law T.  Both controls
died at OTHER sieve stages — Law T is not vacuously false. -/
theorem control_nine_fours :
    lawT_admissible [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by decide

end FloodParityPort

#print axioms FloodParityPort.two_set_dichotomy
#print axioms FloodParityPort.swap_pair_invariant
#print axioms FloodParityPort.orbit_trichotomy
#print axioms FloodParityPort.orbit_trichotomy_exclusive
#print axioms FloodParityPort.allSeventeen_length
#print axioms FloodParityPort.massacre
#print axioms FloodParityPort.massacre_prop
#print axioms FloodParityPort.control_triangle
#print axioms FloodParityPort.control_nine_fours
