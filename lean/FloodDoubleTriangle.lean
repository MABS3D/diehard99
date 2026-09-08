/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! Saturation and partition lemmas for a triangle of double quotient edges.
The row equations are explicit hypotheses. This module does not construct
the nine-vertex grid or the orbit presentation from an automorphism.
-/

open Finset

namespace FloodDoubleTriangle

/-- Subtracting the degree equation from the diagonal Gram equation counts
the double entries; there is no search through possible rows. -/
theorem two_double_entries {V : Type*} (s : Finset V) (d : V → ℕ) (m : ℕ)
    (hb : ∀ v ∈ s, d v ≤ 2)
    (hrow : (∑ v ∈ s, d v) + m = 14)
    (hsq : (∑ v ∈ s, d v ^ 2) + m = 18) :
    (s.filter (fun v => d v = 2)).card = 2 := by
  classical
  have he : (∑ v ∈ s, d v ^ 2) =
      (∑ v ∈ s, d v) + 2 * (s.filter (fun v => d v = 2)).card := by
    rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hvb := hb v hv
    by_cases he : d v = 2
    · simp [he]
    · have hd : d v = 0 ∨ d v = 1 := by omega
      rcases hd with hd | hd <;> simp [hd]
  omega

/-- A contribution of four saturates the off-diagonal Gram equation for
a double edge and forces its incidence labels to be disjoint. -/
theorem pair_saturation {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (D : V → V → ℕ) (label : V → Finset P) (a b c : V)
    (hac : D a c = 2) (hbc : D b c = 2)
    (hpair : (∑ v, D a v * D b v) + 2 + (label a ∩ label b).card = 6) :
    Disjoint (label a) (label b) ∧
      ∀ v, v ≠ c → D a v * D b v = 0 := by
  have hl : 4 ≤ ∑ v, D a v * D b v := by
    have ht := Finset.single_le_sum (f := fun v => D a v * D b v)
      (fun v _ => Nat.zero_le _) (Finset.mem_univ c)
    simpa [hac, hbc] using ht
  have hsum : (∑ v, D a v * D b v) = 4 := by omega
  have hint : (label a ∩ label b).card = 0 := by omega
  refine ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hint), ?_⟩
  intro v hvc
  have hsub : ({v,c} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun v => D a v * D b v)
  have hne : v ∉ ({c} : Finset V) := by simpa using hvc
  simp only [Finset.sum_insert hne, Finset.sum_singleton, hac, hbc, hsum] at hle
  omega

/-- The disjoint labels and the disjoint external row supports simultaneously
exhaust their two ambient sets. -/
theorem partitions_from_capacity {P V : Type*} [Fintype P] [Fintype V]
    [DecidableEq P] [DecidableEq V]
    (A B C : Finset P) (U W Z : Finset V)
    (hp : Fintype.card P = 6) (hv : Fintype.card V = 24)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z)
    (hU : U.card + A.card = 10)
    (hW : W.card + B.card = 10)
    (hZ : Z.card + C.card = 10) :
    A ∪ B ∪ C = Finset.univ ∧ U ∪ W ∪ Z = Finset.univ := by
  have hABC : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩),
      Finset.card_union_of_disjoint hAB]
  have hUWZ : (U ∪ W ∪ Z).card = U.card + W.card + Z.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hUZ,hWZ⟩),
      Finset.card_union_of_disjoint hUW]
  have hpbound := Finset.card_le_univ (A ∪ B ∪ C)
  have hvbound := Finset.card_le_univ (U ∪ W ∪ Z)
  have hcP : (A ∪ B ∪ C).card = Fintype.card P := by omega
  have hcV : (U ∪ W ∪ Z).card = Fintype.card V := by omega
  exact ⟨Finset.eq_univ_of_card _ hcP, Finset.eq_univ_of_card _ hcV⟩

end FloodDoubleTriangle

#print axioms FloodDoubleTriangle.two_double_entries
#print axioms FloodDoubleTriangle.pair_saturation
#print axioms FloodDoubleTriangle.partitions_from_capacity
