/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
# Arithmetic and local norm portions of the pencil t = 27 proof

Source: docs/LOGIC-T27-2026-09-07.md, Sections 2, 4, 5, 6 and 9.
These are genuine finite-sum and real-algebra lemmas. The graph-to-quotient
bridge and the CGSS classification are NOT assumptions hidden as axioms,
and are NOT formalized by this file. In particular this file does not prove
the nonexistence theorem for an actual strongly regular graph.

No configuration enumeration, `decide`, `native_decide`, `sorry`, or new
axioms are used. The tactics produce kernel-checked algebraic proofs.
-/

namespace FloodT27

open scoped BigOperators InnerProductSpace

/-- Section 1: equality of the first and second row moments forces binary entries. -/
theorem triangle_row_binary {n : ℕ} (f : Fin n → ℕ)
    (h : ∑ i, (f i)^2 = ∑ i, f i) : ∀ i, f i = 0 ∨ f i = 1 := by
  have hle : ∀ i, f i ≤ (f i)^2 := by
    intro i
    nlinarith
  have hzero : ∑ i, ((f i)^2 - f i) = 0 := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i), h, Nat.sub_self]
  intro i
  have hi := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
  have hs : (f i)^2 ≤ f i := Nat.sub_eq_zero_iff_le.mp hi
  have hf : f i ≤ 1 := by nlinarith
  omega

/-- Section 1: nontriangle row moments exclude every entry at least three. -/
theorem nontriangle_row_le_two {n : ℕ} (f : Fin n → ℕ)
    (hfirst : ∑ i, f i = 14) (hsecond : ∑ i, (f i)^2 = 18) :
    ∀ i, f i ≤ 2 := by
  have hle : ∀ i, f i ≤ (f i)^2 := by
    intro i
    nlinarith
  have hsum : ∑ i, ((f i)^2 - f i) = 4 := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i), hfirst, hsecond]
  intro i
  have hi : (f i)^2 - f i ≤ 4 := by
    calc
      (f i)^2 - f i ≤ ∑ j, ((f j)^2 - f j) :=
        Finset.single_le_sum (f := fun j : Fin n => (f j)^2 - f j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = 4 := hsum
  have hsq : (f i)^2 ≤ f i + 4 := by omega
  nlinarith

lemma finite_cauchy (n : ℕ) (f : Fin n → ℝ) :
    (∑ i, f i) ^ 2 ≤ n * ∑ i, (f i) ^ 2 := by
  simpa [mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ)))

/-- Section 4: both Cauchy inequalities are proved from the degree lists. -/
theorem decoration_edges_le_three
    (q : ℝ) (m : Fin 27 → ℝ) (a : Fin 6 → ℝ)
    (_hq : 0 ≤ q)
    (hm : ∑ i, m i = 60 - 2 * q)
    (ha : ∑ i, a i = 2 * q)
    (hsq : ∑ i, (m i) ^ 2 = 168 - 18 * q - ∑ i, (a i) ^ 2) :
    q ≤ 3 := by
  have hmc := finite_cauchy 27 m
  have hac := finite_cauchy 6 a
  rw [hm] at hmc
  rw [ha] at hac
  norm_num at hmc hac
  have hpoly : 11 * q ^ 2 + 123 * q ≤ 468 := by
    nlinarith [hsq]
  by_contra h
  have hq3 : 3 < q := lt_of_not_ge h
  nlinarith [sq_nonneg (q - 3)]

lemma sum_sq_sub_const (n : ℕ) (f : Fin n → ℝ) (c : ℝ) :
    ∑ i, (f i - c) ^ 2 =
      (∑ i, (f i) ^ 2) - 2 * c * (∑ i, f i) + n * c ^ 2 := by
  calc
    ∑ i, (f i - c) ^ 2 = ∑ i, ((f i) ^ 2 - (2 * c) * f i + c ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp

lemma all_eq_of_sum_sq_sub_eq_zero (n : ℕ) (f : Fin n → ℝ) (c : ℝ)
    (h : ∑ i, (f i - c) ^ 2 = 0) : ∀ i, f i = c := by
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (f j - c))).mp h i (Finset.mem_univ i)
  nlinarith

/-- Section 4 equality: q = 3 forces every row sum two and every A-degree one. -/
theorem equality_degree_lists
    (m : Fin 27 → ℝ) (a : Fin 6 → ℝ)
    (hm : ∑ i, m i = 54)
    (ha : ∑ i, a i = 6)
    (hsq : ∑ i, (m i) ^ 2 + ∑ i, (a i) ^ 2 = 114) :
    (∀ i, m i = 2) ∧ (∀ i, a i = 1) := by
  have hm0 : 0 ≤ ∑ i, (m i - 2) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha0 : 0 ≤ ∑ i, (a i - 1) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : (∑ i, (m i - 2) ^ 2) + (∑ i, (a i - 1) ^ 2) = 0 := by
    rw [sum_sq_sub_const, sum_sq_sub_const, hm, ha]
    norm_num
    linarith
  constructor
  · apply all_eq_of_sum_sq_sub_eq_zero
    linarith
  · apply all_eq_of_sum_sq_sub_eq_zero
    linarith

/-- Section 6: the two-triangle row cap forces the equality case. -/
theorem two_triangles_force_equality
    (q : ℝ) (m : Fin 27 → ℝ)
    (hq : q ≤ 3) (hm : ∑ i, m i = 60 - 2 * q)
    (hrow : ∀ i, m i ≤ 2) :
    q = 3 ∧ ∀ i, m i = 2 := by
  have hsum : ∑ i, m i ≤ (54 : ℝ) := by
    calc
      ∑ i, m i ≤ ∑ _i : Fin 27, (2 : ℝ) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = 54 := by norm_num
  have hqeq : q = 3 := by linarith
  refine ⟨hqeq, ?_⟩
  have hzero : ∑ i, (2 - m i) = (0 : ℝ) := by
    simp only [Finset.sum_sub_distrib]
    norm_num
    linarith
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (hrow j))).mp hzero i
      (Finset.mem_univ i)
  linarith

/-- Section 2, ordinary line graph: the graph-theoretic degree bounds are inputs. -/
theorem ordinary_line_count_impossible (n : ℕ)
    (hsize : 8 ≤ n) (hdegreeSum : 7 * n ≤ 54) : False := by
  omega

/-- Section 2, petals: the numerical constraints exclude the generalized-line alternative.
The incidence representation and its rank bound must still be supplied geometrically. -/
theorem petal_count_impossible (n s b : ℕ)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hrank : n + s ≤ 10)
    (hvertices : b + 2 * s = 27)
    (hpetal : 16 ≤ n - 1 + 2 * s)
    (hsimple : 2 * b ≤ n * (n - 1)) : False := by
  have hs7 : 7 ≤ s := by omega
  have hn3 : n ≤ 3 := by omega
  have hs9 : s ≤ 9 := by omega
  have hb9 : 9 ≤ b := by omega
  have hn2 : n - 1 ≤ 2 := by omega
  have hprod : n * (n - 1) ≤ 6 := by
    calc
      n * (n - 1) ≤ 3 * 2 := Nat.mul_le_mul hn3 hn2
      _ = 6 := by norm_num
  omega

/-- Section 9: the three exact row-count identities force a zero row. -/
theorem undecorated_cycle_has_zero_row (n0 n2 n4 n6 : ℕ)
    (hcount : n0 + n2 + n4 + n6 = 27)
    (hweight : n2 + 2 * n4 + 3 * n6 = 30)
    (hpairs : n4 + 3 * n6 = 6) : 1 ≤ n0 := by
  omega

/-- Section 5: the norm obstruction after the eight-dimensional Gram coordinates
have been established. This is the algebraic obstruction, not the coordinate bridge. -/
theorem local_gram_norm_impossible (α : ℝ) (β : Fin 6 → ℝ)
    (hp : ∀ i, α + β i = 0 ∨ α + β i = 1)
    (hm : ∀ i, α - β i = 0 ∨ α - β i = 1)
    (hnorm : (1 / 2 : ℝ) + α ^ 2 + ∑ i, (β i) ^ 2 = 2) : False := by
  by_cases hα : α = (1 / 2 : ℝ)
  · have hb : ∀ i, (β i) ^ 2 = (1 / 4 : ℝ) := by
      intro i
      rcases hp i with hi | hi <;> nlinarith
    simp_rw [hb] at hnorm
    norm_num at hnorm
    nlinarith
  · have hb : ∀ i, β i = 0 := by
      intro i
      have hp' : (α + β i) ^ 2 = α + β i := by
        rcases hp i with h | h <;> nlinarith
      have hm' : (α - β i) ^ 2 = α - β i := by
        rcases hm i with h | h <;> nlinarith
      have hprod : (2 * α - 1) * β i = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact False.elim (hα (by linarith))
      · exact h
    simp_rw [hb] at hnorm
    norm_num at hnorm
    rcases hp 0 with hi | hi <;> rw [hb] at hi <;> nlinarith

/-- Section 5 as a geometric theorem: an orthonormal eight-frame already fills
any space of dimension at most eight. Parseval then gives the norm obstruction.
The construction of this frame from the twelve paired graph roots is still
a separate bridge; no coordinate expansion is assumed in this theorem. -/
theorem local_orthonormal_frame_impossible
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (w : Fin 2 ⊕ Fin 6 → E) (hw : Orthonormal ℝ w)
    (hdim : Module.finrank ℝ E ≤ 8) (y : E)
    (hnorm : ‖y‖ ^ 2 = 2)
    (hvertical : ⟪w (Sum.inl 1), y⟫_ℝ = Real.sqrt 2 / 2)
    (hp : ∀ i, ⟪w (Sum.inl 0) + w (Sum.inr i), y⟫_ℝ = 0 ∨
      ⟪w (Sum.inl 0) + w (Sum.inr i), y⟫_ℝ = 1)
    (hm : ∀ i, ⟪w (Sum.inl 0) - w (Sum.inr i), y⟫_ℝ = 0 ∨
      ⟪w (Sum.inl 0) - w (Sum.inr i), y⟫_ℝ = 1) : False := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin 6) = Module.finrank ℝ E := by
    have hlow := hw.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin] at hlow ⊢
    omega
  let b : OrthonormalBasis (Fin 2 ⊕ Fin 6) ℝ E :=
    OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have hb : (b : (Fin 2 ⊕ Fin 6) → E) = w := OrthonormalBasis.coe_mk _ _
  have hparse := b.sum_sq_inner_right y
  simp [hb, Fintype.sum_sum_type, Fin.sum_univ_succ] at hparse
  have hvertical_sq : ⟪w (Sum.inl 1), y⟫_ℝ ^ 2 = (1/2 : ℝ) := by
    rw [hvertical]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  apply local_gram_norm_impossible ⟪w (Sum.inl 0), y⟫_ℝ
    (fun i => ⟪w (Sum.inr i), y⟫_ℝ)
  · simpa only [inner_add_left] using hp
  · simpa only [inner_sub_left] using hm
  · simp [Fin.sum_univ_succ]
    rw [hnorm] at hparse
    nlinarith [hvertical_sq]

end FloodT27
