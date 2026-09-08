/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
# The two explicit positive blocks in the t = 27 proof

Source: Sections 6 and 8 of docs/LOGIC-T27-2026-09-07.md.
Both matrices below are exactly 11 K = 11 D + 44 I - 6 J, in the
displayed labeling of those sections. Their positivity is proved by
uniform polynomial inequalities, not by eigenvalue approximations or
enumeration of possible graphs. Fixed matrix entries are normalized only
to connect each displayed matrix with its quadratic form.

This file does not prove that an arbitrary quotient has one of these
forms; that structural reduction is a separate, unformalized bridge.
-/

namespace FloodT27PositiveBlocks

noncomputable section

open Matrix
open scoped BigOperators Matrix

def twoTrianglesK11 : Matrix (Fin 6) (Fin 6) ℝ := !![
  38, 16, 16, 5, -6, -6;
  16, 38, 16, -6, 5, -6;
  16, 16, 38, -6, -6, 5;
  5, -6, -6, 38, 16, 16;
  -6, 5, -6, 16, 38, 16;
  -6, -6, 5, 16, 16, 38]

def mixedMatchingK11 : Matrix (Fin 6) (Fin 6) ℝ := !![
  38, -6, -6, 5, 16, 16;
  -6, 38, 5, 16, -6, 16;
  -6, 5, 38, 16, 16, -6;
  5, 16, 16, 38, -6, -6;
  16, -6, 16, -6, 38, 5;
  16, 16, -6, -6, 5, 38]

private lemma square_sum_positive {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, (x i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra h
  have hzero : ∑ i, (x i) ^ 2 = 0 := le_antisymm (le_of_not_gt h) hnonneg
  apply hx
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j))).mp hzero i (Finset.mem_univ i)
  change x i = 0
  exact sq_eq_zero_iff.mp hi

private lemma two_triangles_quadratic_lower (a b c d e f : ℝ) :
    11 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) ≤
      38 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
      32 * (a*b + a*c + b*c + d*e + d*f + e*f) +
      10 * (a*d + b*e + c*f) -
      12 * (a*e + a*f + b*d + b*f + c*d + c*e) := by
  nlinarith [sq_nonneg (a+d), sq_nonneg (b+e), sq_nonneg (c+f),
    sq_nonneg (a+b+c), sq_nonneg (d+e+f), sq_nonneg (a+b+c-d-e-f)]

theorem twoTriangles_lower (x : Fin 6 → ℝ) :
    11 * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (twoTrianglesK11 *ᵥ x) := by
  have h := two_triangles_quadratic_lower (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  simp [dotProduct, Matrix.mulVec, twoTrianglesK11, Fin.sum_univ_succ]
  nlinarith

theorem twoTriangles_positive_definite : twoTrianglesK11.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change twoTrianglesK11ᴴ = twoTrianglesK11
    apply Matrix.ext_iff.mp
    norm_num [Fin.forall_fin_succ, Matrix.conjTranspose_apply, twoTrianglesK11]
  · intro x hx
    have hp := square_sum_positive x hx
    have hl := twoTriangles_lower x
    simpa only [star_trivial] using (show 0 < x ⬝ᵥ (twoTrianglesK11 *ᵥ x) by linarith)

def plusForm (x y z : ℝ) : ℝ :=
  5*x^2 + 4*y^2 + 4*z^2 + 4*x*y + 4*x*z + 6*y*z -
    (12/11) * (x+y+z)^2

def minusForm (x y z : ℝ) : ℝ :=
  3*x^2 + 4*y^2 + 4*z^2 - 4*x*y - 4*x*z - 2*y*z

/-- The symmetric three-dimensional block has lower bound one. -/
theorem plusForm_lower (x y z : ℝ) :
    x^2 + y^2 + z^2 ≤ plusForm x y z := by
  unfold plusForm
  nlinarith [sq_nonneg (x+y+z), sq_nonneg (-2*x+y+z)]

/-- A rational lower bound for the antisymmetric block avoids sqrt(2) entirely. -/
theorem minusForm_lower (x y z : ℝ) :
    (x^2 + y^2 + z^2) / 8 ≤ minusForm x y z := by
  unfold minusForm
  nlinarith [sq_nonneg (x - (16/23)*(y+z)), sq_nonneg (y+z), sq_nonneg (y-z)]

theorem mixedMatching_quadratic_identity (v : Fin 6 → ℝ) :
    v ⬝ᵥ (mixedMatchingK11 *ᵥ v) =
      (11/2) * (plusForm (v 0+v 3) (v 1+v 4) (v 2+v 5) +
        minusForm (v 0-v 3) (v 1-v 4) (v 2-v 5)) := by
  simp [dotProduct, Matrix.mulVec, mixedMatchingK11, Fin.sum_univ_succ,
    plusForm, minusForm]
  ring

theorem mixedMatching_lower (v : Fin 6 → ℝ) :
    (11/8) * (∑ i, (v i)^2) ≤ v ⬝ᵥ (mixedMatchingK11 *ᵥ v) := by
  have hp := plusForm_lower (v 0+v 3) (v 1+v 4) (v 2+v 5)
  have hm := minusForm_lower (v 0-v 3) (v 1-v 4) (v 2-v 5)
  rw [mixedMatching_quadratic_identity]
  simp [Fin.sum_univ_succ]
  nlinarith [sq_nonneg (v 0+v 3), sq_nonneg (v 1+v 4), sq_nonneg (v 2+v 5)]

theorem mixedMatching_positive_definite : mixedMatchingK11.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change mixedMatchingK11ᴴ = mixedMatchingK11
    apply Matrix.ext_iff.mp
    norm_num [Fin.forall_fin_succ, Matrix.conjTranspose_apply, mixedMatchingK11]
  · intro x hx
    have hp := square_sum_positive x hx
    have hl := mixedMatching_lower x
    simpa only [star_trivial] using (show 0 < x ⬝ᵥ (mixedMatchingK11 *ᵥ x) by linarith)

end

end FloodT27PositiveBlocks
