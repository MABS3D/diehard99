/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodT27Arithmetic

/-!
# Degree moments from the actual t = 27 quotient blocks

The scalar moments in Section 4 of `docs/LOGIC-T27-2026-09-07.md` are derived
here from the rectangular incidence matrix and its lower quotient block.
The input is matrix multiplication and row/column sums, not the desired
scalar moment identities. All sums are symbolic; no configurations are searched.
-/

namespace FloodT27DegreeMoments

open Matrix
open scoped BigOperators

/-- The sum of all entries of a Gram matrix is the sum of squared row sums. -/
theorem sum_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    ∑ u, ∑ v, (Mᵀ * M) u v = ∑ i, (∑ u, M i u) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset κ))
    (t := (Finset.univ : Finset ι))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]

/-- Symmetry turns the sum of the entries of D² into squared row sums. -/
theorem sum_square {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (hD : D.IsSymm) :
    ∑ u, ∑ v, (D ^ 2) u v = ∑ u, (∑ v, D u v) ^ 2 := by
  rw [pow_two, ← hD.eq]
  exact sum_gram D

/-- Both moments follow from the lower block of the quotient equation. -/
theorem degree_moments
    (M : Matrix (Fin 27) (Fin 6) ℝ) (D : Matrix (Fin 6) (Fin 6) ℝ)
    (a : Fin 6 → ℝ) (q : ℝ)
    (hD : D.IsSymm)
    (hrow : ∀ u, ∑ v, D u v = 4 + a u)
    (hcol : ∀ u, ∑ i, M i u = 10 - a u)
    (hgram : Mᵀ * M = (6 : ℝ) • (fun _ _ => 1) + (12 : ℝ) • 1 - D^2 - D)
    (ha : ∑ u, a u = 2 * q) :
    (∑ i, ∑ u, M i u = 60 - 2 * q) ∧
    (∑ i, (∑ u, M i u)^2 = 168 - 18 * q - ∑ u, (a u)^2) := by
  have hm : ∑ i, ∑ u, M i u = 60 - 2 * q := by
    rw [Finset.sum_comm]
    simp_rw [hcol]
    simp [Finset.sum_sub_distrib, ha]
  refine ⟨hm, ?_⟩
  have hsD : ∑ u, ∑ v, D u v = 24 + 2 * q := by
    simp_rw [hrow]
    simp [Finset.sum_add_distrib, ha]
  have hsD2 : ∑ u, ∑ v, (D^2) u v = 96 + 16 * q + ∑ u, (a u)^2 := by
    rw [sum_square D hD]
    simp_rw [hrow]
    calc
      ∑ u, (4 + a u)^2 = ∑ u, (16 + 8 * a u + (a u)^2) := by
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha]; ring
  rw [← sum_gram M, hgram]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hconst : ∑ _u : Fin 6, ∑ _v : Fin 6, (6 : ℝ) * 1 = 216 := by norm_num
  have hdiag : ∑ u : Fin 6, ∑ v : Fin 6, (12 : ℝ) * (if u = v then 1 else 0) = 72 := by
    simp
  rw [hconst, hdiag, hsD2, hsD]
  ring

/-- The bound q ≤ 3 now consumes actual matrix data. -/
theorem decoration_edges_le_three
    (M : Matrix (Fin 27) (Fin 6) ℝ) (D : Matrix (Fin 6) (Fin 6) ℝ)
    (a : Fin 6 → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hD : D.IsSymm)
    (hrow : ∀ u, ∑ v, D u v = 4 + a u)
    (hcol : ∀ u, ∑ i, M i u = 10 - a u)
    (hgram : Mᵀ * M = (6 : ℝ) • (fun _ _ => 1) + (12 : ℝ) • 1 - D^2 - D)
    (ha : ∑ u, a u = 2 * q) : q ≤ 3 := by
  obtain ⟨hm, hsq⟩ := degree_moments M D a q hD hrow hcol hgram ha
  exact FloodT27.decoration_edges_le_three q (fun i => ∑ u, M i u) a hq hm ha hsq

/-- At q = 3, the quotient equations force every M-row sum to be two
and every decoration degree to be one. -/
theorem equality_degree_lists
    (M : Matrix (Fin 27) (Fin 6) ℝ) (D : Matrix (Fin 6) (Fin 6) ℝ)
    (a : Fin 6 → ℝ)
    (hD : D.IsSymm)
    (hrow : ∀ u, ∑ v, D u v = 4 + a u)
    (hcol : ∀ u, ∑ i, M i u = 10 - a u)
    (hgram : Mᵀ * M = (6 : ℝ) • (fun _ _ => 1) + (12 : ℝ) • 1 - D^2 - D)
    (ha : ∑ u, a u = 6) :
    (∀ i, ∑ u, M i u = 2) ∧ (∀ u, a u = 1) := by
  obtain ⟨hm, hsq⟩ := degree_moments M D a 3 hD hrow hcol hgram (by simpa using ha)
  apply FloodT27.equality_degree_lists (fun i => ∑ u, M i u) a
  · norm_num at hm
    exact hm
  · exact ha
  · linarith

end FloodT27DegreeMoments
