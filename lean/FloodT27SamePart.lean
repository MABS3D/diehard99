/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
# Uniform positivity for same-part chords of the six-cycle

Section 7 of docs/LOGIC-T27-2026-09-07.md is proved here for all real edge
weights in [0,1], with positive total weight. This includes every nonempty
simple A supported within the two parts. The proof is a single polynomial
sum-of-squares identity, not an enumeration of chord configurations.

The matrix is 11 K. The separate combinatorial reduction showing that
q = 1 or 2 forces same-part chords is not formalized here.
-/

namespace FloodT27SamePart

noncomputable section

open Matrix
open scoped BigOperators Matrix

def samePartK11 (w : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := !![
  38, 11*w 0-6, 11*w 1-6, -6, 16, 16;
  11*w 0-6, 38, 11*w 2-6, 16, -6, 16;
  11*w 1-6, 11*w 2-6, 38, 16, 16, -6;
  -6, 16, 16, 38, 11*w 3-6, 11*w 4-6;
  16, -6, 16, 11*w 3-6, 38, 11*w 5-6;
  16, 16, -6, 11*w 4-6, 11*w 5-6, 38]

def differences (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![v 0-v 1, v 0-v 2, v 1-v 2, v 3-v 4, v 3-v 5, v 4-v 5]

def pairSums (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![v 0+v 1, v 0+v 2, v 1+v 2, v 3+v 4, v 3+v 5, v 4+v 5]

def crossDifferences (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(v 0-v 3)-(v 1-v 4), (v 0-v 3)-(v 2-v 5), (v 1-v 4)-(v 2-v 5)]

/-- A rational SOS certificate valid for arbitrary six edge weights. -/
theorem samePart_sos (w v : Fin 6 → ℝ) :
    v ⬝ᵥ (samePartK11 w *ᵥ v) = 11 * (
      (1/6) * (∑ i, (differences v i)^2) +
      (26/33) * (∑ i, v i)^2 +
      (2/3) * (∑ i, (crossDifferences v i)^2) +
      (1/2) * (∑ i, ((1-w i)*(differences v i)^2 + w i*(pairSums v i)^2))) := by
  simp [samePartK11, differences, pairSums, crossDifferences,
    dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

private lemma zero_of_sum_squares_zero (v : Fin 6 → ℝ)
    (h : ∑ i, (v i)^2 = 0) : v = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j))).mp h i (Finset.mem_univ i)
  change v i = 0
  exact sq_eq_zero_iff.mp hi

/-- Every nonempty weighted same-part decoration makes the six-dimensional
matrix strictly positive definite. -/
theorem samePart_positive_definite (w : Fin 6 → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hnonempty : 0 < ∑ i, w i) :
    (samePartK11 w).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (samePartK11 w)ᴴ = samePartK11 w
    apply Matrix.ext_iff.mp
    simp [Fin.forall_fin_succ, Matrix.conjTranspose_apply, samePartK11]
  · intro v hv
    simp only [star_trivial]
    have hd : 0 ≤ ∑ i, (differences v i)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have ht : 0 ≤ (∑ i, v i)^2 := sq_nonneg _
    have hc : 0 ≤ ∑ i, (crossDifferences v i)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have he : 0 ≤ ∑ i, ((1-w i)*(differences v i)^2 + w i*(pairSums v i)^2) := by
      apply Finset.sum_nonneg
      intro i _
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hw i).2) (sq_nonneg _))
        (mul_nonneg (hw i).1 (sq_nonneg _))
    by_contra hpos
    have hle : v ⬝ᵥ (samePartK11 w *ᵥ v) ≤ 0 := le_of_not_gt hpos
    have hsos := samePart_sos w v
    have hd0 : ∑ i, (differences v i)^2 = 0 := by nlinarith
    have ht0 : ∑ i, v i = 0 := by
      have : (∑ i, v i)^2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    have hdiff : differences v = 0 := zero_of_sum_squares_zero _ hd0
    have h01 := congrFun hdiff 0
    have h02 := congrFun hdiff 1
    have h34 := congrFun hdiff 3
    have h35 := congrFun hdiff 4
    simp [differences] at h01 h02 h34 h35
    have hv1 : v 1 = v 0 := by linarith
    have hv2 : v 2 = v 0 := by linarith
    have hv4 : v 4 = v 3 := by linarith
    have hv5 : v 5 = v 3 := by linarith
    have hv3 : v 3 = -v 0 := by
      simp [Fin.sum_univ_succ, hv1, hv2, hv4, hv5] at ht0
      linarith
    have hquad : v ⬝ᵥ (samePartK11 w *ᵥ v) =
        22 * (v 0)^2 * (∑ i, w i) := by
      simp [samePartK11, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        hv1, hv2, hv4, hv5, hv3]
      ring
    have hprod : (v 0)^2 * (∑ i, w i) = 0 := by
      have hp : 0 ≤ (v 0)^2 * (∑ i, w i) := mul_nonneg (sq_nonneg _) hnonempty.le
      nlinarith [hquad]
    have hv0 : v 0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt hnonempty))
    apply hv
    apply zero_of_sum_squares_zero
    simp [Fin.sum_univ_succ, hv1, hv2, hv4, hv5, hv3, hv0]

end

end FloodT27SamePart
