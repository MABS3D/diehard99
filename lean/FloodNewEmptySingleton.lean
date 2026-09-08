/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! Weighted-matrix saturation for the four Q-columns in the singleton
double-neighbour case. Indices 0,1 are the distinct columns adjacent to
the two double neighbours; indices 2,3 are the other two columns.
This is a labelled matrix proof, not a search over weighted graphs. -/

namespace FloodNewEmptySingleton

open Finset BigOperators

/-- The two Q-neighbours supplied by the singleton double columns must
be distinct, because each consumes weight two from a budget at most two. -/
theorem double_targets_distinct {I : Type*} [DecidableEq I]
    (a b : I) (m remainder : I → ℕ)
    (hm : ∀ i, 3 ≤ m i)
    (hflow : ∀ i, 2 * (if i = a then 1 else 0) +
      2 * (if i = b then 1 else 0) + remainder i + m i = 5) : a ≠ b := by
  intro hab
  subst b
  have hh := hflow a
  have hl := hm a
  simp at hh
  omega

/-- The quotient flow on four actual Q-columns forces zero internal
rows at 0,1 and exactly the single edge 2--3; the sizes are 3,3,4,4.
The separate support reduction placing the two double targets at 0,1
is not assumed to have been formalized merely by this declaration. -/
theorem four_column_support (D : Matrix (Fin 4) (Fin 4) ℕ)
    (m : Fin 4 → ℕ)
    (hdiag : ∀ i, D i i = 0) (hsym : ∀ i j, D i j = D j i)
    (hm : ∀ i, 3 ≤ m i) (htotal : ∑ i, m i = 14)
    (hflow : ∀ i, 2 * (if i = 0 then 1 else 0) +
      2 * (if i = 1 then 1 else 0) + (∑ j, D i j) + m i = 5) :
    m 0 = 3 ∧ m 1 = 3 ∧ m 2 = 4 ∧ m 3 = 4 ∧
      (∀ j, D 0 j = 0) ∧ (∀ j, D 1 j = 0) ∧ D 2 3 = 1 ∧ D 3 2 = 1 := by
  have hf₀ := hflow 0
  have hf₁ := hflow 1
  norm_num at hf₀ hf₁
  have hm₀ := hm 0
  have hm₁ := hm 1
  have hs₀ : (∑ j, D 0 j) = 0 := by omega
  have hs₁ : (∑ j, D 1 j) = 0 := by omega
  have he₀ : m 0 = 3 := by omega
  have he₁ : m 1 = 3 := by omega
  have hz₀ : ∀ j, D 0 j = 0 := by
    intro j
    have hh : D 0 j ≤ ∑ k, D 0 k :=
      single_le_sum (fun k _ => Nat.zero_le (D 0 k)) (mem_univ j)
    omega
  have hz₁ : ∀ j, D 1 j = 0 := by
    intro j
    have hh : D 1 j ≤ ∑ k, D 1 k :=
      single_le_sum (fun k _ => Nat.zero_le (D 1 k)) (mem_univ j)
    omega
  have hc₀ : ∀ j, D j 0 = 0 := by intro j; rw [hsym, hz₀]
  have hc₁ : ∀ j, D j 1 = 0 := by intro j; rw [hsym, hz₁]
  have hf₂ := hflow 2
  have hf₃ := hflow 3
  have h21 : (2 : Fin 4) ≠ 1 := by intro h; have hh := congrArg Fin.val h; norm_num at hh
  have h31 : (3 : Fin 4) ≠ 1 := by intro h; have hh := congrArg Fin.val h; norm_num at hh
  have h20 : (2 : Fin 4) ≠ 0 := by intro h; have hh := congrArg Fin.val h; norm_num at hh
  have h30 : (3 : Fin 4) ≠ 0 := by intro h; have hh := congrArg Fin.val h; norm_num at hh
  have hs3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  norm_num [Fin.sum_univ_succ, hs3, h21, h31, h20, h30, hc₀, hc₁, hdiag] at hf₂ hf₃
  have ht : m 0 + m 1 + m 2 + m 3 = 14 := by
    simpa [Fin.sum_univ_succ, add_assoc] using htotal
  have hsym23 := hsym 2 3
  refine ⟨he₀, he₁, ?_, ?_, hz₀, hz₁, ?_, ?_⟩ <;> omega

end FloodNewEmptySingleton
