/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! The norm proof of label matching, over genuine finite incidence sets.
The alignment premise is separated and named; it must be obtained from
the unique common orbit of a skeleton edge, not assumed to be the theorem.
-/

open Finset

namespace FloodLabelMatching

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]

/-- The unique covering column and absence of a skeleton common neighbor
follow together from the real edge-coverage equation. -/
theorem unique_edge_cover (s : Finset B) (u : B) (hu : u ∈ s)
    (c : ℕ) (h : s.card + c = 1) : c = 0 ∧ s = {u} := by
  have hs := Finset.card_pos.mpr ⟨u, hu⟩
  have hc : c = 0 := by omega
  refine ⟨hc, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    have hcard : s.card ≤ 1 := by omega
    have hvu := Finset.card_le_one.mp hcard v hv u hu
    simpa [hvu]
  · simp only [Finset.card_singleton]
    omega

/-- A finite set of aligned terms sums to its cardinality times the phase. -/
theorem aligned_sum (s : Finset P) (f : P → ℂ) (z : ℂ)
    (hon : ∀ p ∈ s, f p = z) (hoff : ∀ p ∉ s, f p = 0) :
    ∑ p, f p = (s.card : ℂ) * z := by
  have hterm : ∀ p, f p = if p ∈ s then z else 0 := by
    intro p
    by_cases hp : p ∈ s <;> simp [hp, hon, hoff]
  simp_rw [hterm]
  simp

/-- The edge phase is obtained from the top character equation once
the real edge count identifies its unique covering column. -/
theorem edge_phase_alignment (S : B → Finset P) (Y : P → B → ℂ)
    (p q : P) (u : B) (g : ℂ)
    (hYzero : ∀ r j, r ∉ S j → Y r j = 0)
    (hcover : ∀ j, p ∈ S j → q ∈ S j → j = u)
    (hunit : ‖Y q u‖ = 1)
    (htop : ∑ j, Y p j * star (Y q j) = g) :
    g * Y q u = Y p u := by
  have hsum : (∑ j, Y p j * star (Y q j)) = Y p u * star (Y q u) := by
    apply Finset.sum_eq_single u
    · intro j _ hju
      by_cases hpj : p ∈ S j
      · have hqj : q ∉ S j := by
          intro hqj
          exact hju (hcover j hpj hqj)
        simp [hYzero q j hqj]
      · simp [hYzero p j hpj]
    · simp
  have hnorm : star (Y q u) * Y q u = 1 := by
    change (starRingEnd ℂ) (Y q u) * Y q u = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  rw [← htop, hsum, mul_assoc, hnorm, mul_one]

/-- Full triangle-inequality engine, with the actual incidence supports.
The real row sum and complex mixed equation are independent premises. -/
theorem degree_le_one
    (S : B → Finset P) (N : SimpleGraph P) [DecidableRel N.Adj]
    (Y : P → B → ℂ) (G : P → P → ℂ) (F : B → B → ℂ)
    (D : B → B → ℕ) (p : P) (u : B) (hpu : p ∈ S u)
    (hYzero : ∀ r j, r ∉ S j → Y r j = 0)
    (hYunit : ∀ r j, r ∈ S j → ‖Y r j‖ = 1)
    (hGzero : ∀ r q, ¬ N.Adj r q → G r q = 0)
    (hF : ∀ j, ‖F j u‖ ≤ (D j u : ℝ))
    (halign : ∀ q ∈ S u, N.Adj p q → G p q * Y q u = Y p u)
    (hmixed : ∑ j, Y p j * F j u = -(∑ q, G p q * Y q u))
    (hreal : (∑ j ∈ Finset.univ.filter (fun j => p ∈ S j), D j u) +
      ((S u).filter (fun q => N.Adj p q)).card = 3) :
    ((S u).filter (fun q => N.Adj p q)).card ≤ 1 := by
  classical
  let s := (S u).filter (fun q => N.Adj p q)
  let d := s.card
  have hsum : ∑ q, G p q * Y q u = (d : ℂ) * Y p u := by
    apply aligned_sum s
    · intro q hq
      obtain ⟨hqs, hpq⟩ := Finset.mem_filter.mp hq
      exact halign q hqs hpq
    · intro q hq
      by_cases hqs : q ∈ S u
      · have hpq : ¬ N.Adj p q := by
          intro hpq
          exact hq (Finset.mem_filter.mpr ⟨hqs, hpq⟩)
        simp [hGzero p q hpq]
      · simp [hYzero q u hqs]
  have hterm : ∀ j, ‖Y p j * F j u‖ ≤
      (if p ∈ S j then (D j u : ℝ) else 0) := by
    intro j
    by_cases hj : p ∈ S j
    · simpa [hj, norm_mul, hYunit p j hj] using hF j
    · simp [hj, hYzero p j hj]
  have hbound : (d : ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j => p ∈ S j), (D j u : ℝ) := by
    calc
      (d : ℝ) = ‖-(∑ q, G p q * Y q u)‖ := by
        rw [hsum]
        simp [norm_mul, hYunit p u hpu]
      _ = ‖∑ j, Y p j * F j u‖ := congrArg norm hmixed.symm
      _ ≤ ∑ j, ‖Y p j * F j u‖ := norm_sum_le _ _
      _ ≤ ∑ j, if p ∈ S j then (D j u : ℝ) else 0 :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by simp [Finset.sum_filter]
  have hnat : d ≤ ∑ j ∈ Finset.univ.filter (fun j => p ∈ S j), D j u := by
    exact_mod_cast hbound
  change d ≤ 1
  change _ + d = 3 at hreal
  omega

/-- Once the matching bound is proved, every P2 or P3 label is excluded
by its two distinct skeleton neighbors, without an external-design census. -/
theorem exclude_two_neighbors (s : Finset P) (N : SimpleGraph P)
    [DecidableRel N.Adj] (p a b : P)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hpa : N.Adj p a) (hpb : N.Adj p b)
    (hbound : (s.filter (fun q => N.Adj p q)).card ≤ 1) : False := by
  have heq := Finset.card_le_one.mp hbound a
    (Finset.mem_filter.mpr ⟨ha, hpa⟩) b (Finset.mem_filter.mpr ⟨hb, hpb⟩)
  exact hab heq

end FloodLabelMatching

#print axioms FloodLabelMatching.degree_le_one
#print axioms FloodLabelMatching.unique_edge_cover
#print axioms FloodLabelMatching.exclude_two_neighbors
