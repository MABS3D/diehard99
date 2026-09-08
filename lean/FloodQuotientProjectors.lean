/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
Algebraic spectral projectors for a real symmetric quotient of order 33.
Ranks are derived from idempotence and the general trace theorem for projections;
no spectral multiplicities are assumed.
-/

namespace FloodQuotientProjectors

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def J : Matrix ι ι ℝ := fun _ _ => 1

noncomputable def P3 (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 7 : ℝ) • (B + (4 : ℝ) • 1 - (6 / 11 : ℝ) • J)

noncomputable def Pm4 (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 7 : ℝ) • ((3 : ℝ) • 1 - B + (1 / 3 : ℝ) • J)

omit [DecidableEq ι] in
theorem rows_of_regular (B : Matrix ι ι ℝ)
    (hreg : B.mulVec (fun _ => 1) = fun _ => 14) :
    ∀ i, ∑ j, B i j = 14 := by
  intro i
  have h := congrFun hreg i
  simpa [Matrix.mulVec, dotProduct] using h

omit [DecidableEq ι] in
theorem mul_J (B : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, B i j = 14) :
    B * J = (14 : ℝ) • J := by
  ext i j
  simpa [J, Matrix.mul_apply, Matrix.smul_apply] using hrow i

omit [DecidableEq ι] in
theorem J_mul (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14) :
    J * B = (14 : ℝ) • J := by
  ext i j
  simp only [J, Matrix.mul_apply, Matrix.smul_apply, one_mul, smul_eq_mul, mul_one]
  calc
    (∑ k, B k j) = ∑ k, B j k :=
      sum_congr rfl (fun k _ => hsym.apply j k)
    _ = 14 := hrow j

omit [DecidableEq ι] in
theorem J_square (hcard : Fintype.card ι = 33) :
    (J : Matrix ι ι ℝ) * J = (33 : ℝ) • J := by
  ext i j
  simp [J, Matrix.mul_apply, hcard]

theorem projector3_idempotent (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    IsIdempotentElem (P3 B) := by
  have hsq : B * B = (12 : ℝ) • 1 + (6 : ℝ) • J - B :=
    (eq_sub_iff_add_eq).mpr hquad
  change P3 B * P3 B = P3 B
  unfold P3
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [hsq, mul_J B hrow, J_mul B hsym hrow, J_square hcard]
  module

theorem projectorM4_idempotent (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    IsIdempotentElem (Pm4 B) := by
  have hsq : B * B = (12 : ℝ) • 1 + (6 : ℝ) • J - B :=
    (eq_sub_iff_add_eq).mpr hquad
  change Pm4 B * Pm4 B = Pm4 B
  unfold Pm4
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [hsq, mul_J B hrow, J_mul B hsym hrow, J_square hcard]
  module

theorem B_mul_P3 (B : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    B * P3 B = (3 : ℝ) • P3 B := by
  have hsq : B * B = (12 : ℝ) • 1 + (6 : ℝ) • J - B :=
    (eq_sub_iff_add_eq).mpr hquad
  unfold P3
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_one, smul_smul]
  rw [hsq, mul_J B hrow]
  module

theorem B_mul_Pm4 (B : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    B * Pm4 B = (-4 : ℝ) • Pm4 B := by
  have hsq : B * B = (12 : ℝ) • 1 + (6 : ℝ) • J - B :=
    (eq_sub_iff_add_eq).mpr hquad
  unfold Pm4
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_one, smul_smul]
  rw [hsq, mul_J B hrow]
  module

omit [Fintype ι] in
theorem projectors_sum (B : Matrix ι ι ℝ) :
    P3 B + Pm4 B + (1 / 33 : ℝ) • J = 1 := by
  unfold P3 Pm4
  module

omit [DecidableEq ι] in
/-- The constant-direction term vanishes on every eigenvector of eigenvalue other than 14. -/
theorem J_mulVec_eigen_zero (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (x : ι → ℝ) (μ : ℝ) (hμ : μ ≠ 14)
    (hx : B.mulVec x = μ • x) : J.mulVec x = 0 := by
  have h : (14 : ℝ) • J.mulVec x = μ • J.mulVec x := by
    calc
      (14 : ℝ) • J.mulVec x = ((14 : ℝ) • J).mulVec x :=
        (Matrix.smul_mulVec _ _ _).symm
      _ = (J * B).mulVec x := by rw [J_mul B hsym hrow]
      _ = J.mulVec (B.mulVec x) := (Matrix.mulVec_mulVec x J B).symm
      _ = μ • J.mulVec x := by rw [hx, Matrix.mulVec_smul]
  ext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  have hz : (μ - 14) * J.mulVec x i = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hμ)

theorem P3_fixes_eigenvectors (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (x : ι → ℝ) (hx : B.mulVec x = (3 : ℝ) • x) :
    (P3 B).mulVec x = x := by
  have hj := J_mulVec_eigen_zero B hsym hrow x 3 (by norm_num) hx
  unfold P3
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, hx, hj, smul_zero, sub_zero]
  module

theorem Pm4_fixes_eigenvectors (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (x : ι → ℝ) (hx : B.mulVec x = (-4 : ℝ) • x) :
    (Pm4 B).mulVec x = x := by
  have hj := J_mulVec_eigen_zero B hsym hrow x (-4) (by norm_num) hx
  unfold Pm4
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, hx, hj, smul_zero, add_zero]
  module

theorem range_P3_eq_eigenspace (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    LinearMap.range (P3 B).mulVecLin = Module.End.eigenspace B.mulVecLin 3 := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change B.mulVec ((P3 B).mulVec y) = (3 : ℝ) • (P3 B).mulVec y
    rw [Matrix.mulVec_mulVec, B_mul_P3 B hrow hquad, Matrix.smul_mulVec]
  · intro x hx
    have hx' : B.mulVec x = (3 : ℝ) • x := Module.End.mem_eigenspace_iff.mp hx
    exact ⟨x, P3_fixes_eigenvectors B hsym hrow x hx'⟩

theorem range_Pm4_eq_eigenspace (B : Matrix ι ι ℝ) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J) :
    LinearMap.range (Pm4 B).mulVecLin = Module.End.eigenspace B.mulVecLin (-4) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change B.mulVec ((Pm4 B).mulVec y) = (-4 : ℝ) • (Pm4 B).mulVec y
    rw [Matrix.mulVec_mulVec, B_mul_Pm4 B hrow hquad, Matrix.smul_mulVec]
  · intro x hx
    have hx' : B.mulVec x = (-4 : ℝ) • x := Module.End.mem_eigenspace_iff.mp hx
    exact ⟨x, Pm4_fixes_eigenvectors B hsym hrow x hx'⟩

omit [DecidableEq ι] in
theorem trace_J (hcard : Fintype.card ι = 33) :
    Matrix.trace (J : Matrix ι ι ℝ) = 33 := by
  simp [Matrix.trace, J, hcard]

theorem trace_P3 (B : Matrix ι ι ℝ) (t : ℕ)
    (hcard : Fintype.card ι = 33) (htrace : B.trace = 2 * t) :
    (P3 B).trace = (114 + 2 * t) / 7 := by
  simp only [P3, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_one, htrace, trace_J hcard, hcard, smul_eq_mul]
  ring

theorem trace_Pm4 (B : Matrix ι ι ℝ) (t : ℕ)
    (hcard : Fintype.card ι = 33) (htrace : B.trace = 2 * t) :
    (Pm4 B).trace = (110 - 2 * t) / 7 := by
  simp only [Pm4, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_one, htrace, trace_J hcard, hcard, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The rank-trace equality is derived through the range projection of a linear map. -/
theorem trace_eq_rank_of_idempotent {K : Type*} [Field K]
    (P : Matrix ι ι K) (hP : IsIdempotentElem P) :
    P.trace = (P.rank : K) := by
  have hlin : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP.eq]
  have hp : LinearMap.IsProj (LinearMap.range P.toLin') P.toLin' :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hlin
  have h := hp.trace
  rw [Matrix.trace_toLin'_eq] at h
  have hr : P.rank = Module.finrank K (LinearMap.range P.toLin') := by
    simpa only [Matrix.toLin_eq_toLin'] using
      P.rank_eq_finrank_range_toLin (Pi.basisFun K ι) (Pi.basisFun K ι)
  rw [hr]
  exact h

theorem projector_ranks (B : Matrix ι ι ℝ) (t : ℕ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J)
    (htrace : B.trace = 2 * t) :
    ((P3 B).rank : ℝ) = (114 + 2 * t) / 7 ∧
      ((Pm4 B).rank : ℝ) = (110 - 2 * t) / 7 := by
  constructor
  · rw [← trace_eq_rank_of_idempotent _ (projector3_idempotent B hcard hsym hrow hquad)]
    exact trace_P3 B t hcard htrace
  · rw [← trace_eq_rank_of_idempotent _ (projectorM4_idempotent B hcard hsym hrow hquad)]
    exact trace_Pm4 B t hcard htrace

theorem ranks_t27 (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J)
    (htrace : B.trace = 54) :
    (P3 B).rank = 24 ∧ (Pm4 B).rank = 8 := by
  have h := projector_ranks B 27 hcard hsym hrow hquad (by norm_num; exact htrace)
  norm_num at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem ranks_t6 (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J)
    (htrace : B.trace = 12) :
    (P3 B).rank = 18 ∧ (Pm4 B).rank = 14 := by
  have h := projector_ranks B 6 hcard hsym hrow hquad (by norm_num; exact htrace)
  norm_num at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem eigenspace_dimensions_t27 (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J)
    (htrace : B.trace = 54) :
    Module.finrank ℝ (Module.End.eigenspace B.mulVecLin 3) = 24 ∧
      Module.finrank ℝ (Module.End.eigenspace B.mulVecLin (-4)) = 8 := by
  rw [← range_P3_eq_eigenspace B hsym hrow hquad,
    ← range_Pm4_eq_eigenspace B hsym hrow hquad]
  exact ranks_t27 B hcard hsym hrow hquad htrace

theorem eigenspace_dimensions_t6 (B : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = 33) (hsym : B.IsSymm)
    (hrow : ∀ i, ∑ j, B i j = 14)
    (hquad : B * B + B = (12 : ℝ) • 1 + (6 : ℝ) • J)
    (htrace : B.trace = 12) :
    Module.finrank ℝ (Module.End.eigenspace B.mulVecLin 3) = 18 ∧
      Module.finrank ℝ (Module.End.eigenspace B.mulVecLin (-4)) = 14 := by
  rw [← range_P3_eq_eigenspace B hsym hrow hquad,
    ← range_Pm4_eq_eigenspace B hsym hrow hquad]
  exact ranks_t6 B hcard hsym hrow hquad htrace

end FloodQuotientProjectors
