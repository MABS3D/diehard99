/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
# Matrix lemmas for the t = 27 pencil proof

The lemmas here formalize actual PSD/Gram operations used in Sections 2, 3
and 9 of docs/LOGIC-T27-2026-09-07.md. They do not supply the graph quotient,
CGSS classification, or all projector identifications needed to apply
the rank-transfer theorem to the graph quotient.
No new axioms, omitted proofs, configuration enumeration, or decision
procedures are used.
-/

namespace FloodT27Matrices

open Matrix
open scoped BigOperators

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Section 1: the matrix-algebra part of descent from the SRG identity to
the equitable orbit quotient. The characteristic matrix, equitability,
and its left inverse must be constructed from the graph separately. -/
theorem quotient_polynomial_descent
    (X : Matrix (Fin 99) (Fin 99) ℝ)
    (S : Matrix (Fin 99) (Fin 33) ℝ)
    (L : Matrix (Fin 33) (Fin 99) ℝ)
    (B : Matrix (Fin 33) (Fin 33) ℝ)
    (J99 : Matrix (Fin 99) (Fin 99) ℝ)
    (J33 : Matrix (Fin 33) (Fin 33) ℝ)
    (hX : X^2 + X = (12 : ℝ) • 1 + (2 : ℝ) • J99)
    (hXS : X*S = S*B) (hLS : L*S = 1)
    (hJS : J99*S = (3 : ℝ) • (S*J33)) :
    B^2 + B = (12 : ℝ) • 1 + (6 : ℝ) • J33 := by
  have hXS2 : X^2*S = S*B^2 := by
    calc
      X^2*S = X*(X*S) := by rw [pow_two, Matrix.mul_assoc]
      _ = X*(S*B) := by rw [hXS]
      _ = (X*S)*B := by rw [Matrix.mul_assoc]
      _ = (S*B)*B := by rw [hXS]
      _ = S*B^2 := by rw [pow_two, Matrix.mul_assoc]
  have hdesc : S*(B^2+B) = S*((12 : ℝ) • 1 + (6 : ℝ) • J33) := by
    calc
      S*(B^2+B) = (X^2+X)*S := by rw [Matrix.mul_add, Matrix.add_mul, hXS2, hXS]
      _ = ((12 : ℝ) • 1 + (2 : ℝ) • J99)*S := by rw [hX]
      _ = S*((12 : ℝ) • 1 + (6 : ℝ) • J33) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one,
          hJS, smul_smul]
        norm_num
  have h := congrArg (fun T => L*T) hdesc
  simpa only [← Matrix.mul_assoc, hLS, one_mul] using h

/-- Real Gram matrices are PSD. -/
theorem real_gram_posSemidef (R : Matrix m n ℝ) :
    (Rᵀ * R).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self R

/-- A Gram matrix and its factor have the same kernel. -/
theorem gram_kernel_iff (R : Matrix m n ℝ) (x : n → ℝ) :
    (Rᵀ * R) *ᵥ x = 0 ↔ R *ᵥ x = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.conjTranspose_mul_self_mulVec_eq_zero (A := R) (v := x))

/-- In particular, a norm-two Gram representation in eight dimensions has rank at most eight. -/
theorem eight_dimensional_gram_rank (R : Matrix (Fin 8) n ℝ) :
    (Rᵀ * R).rank ≤ 8 := by
  rw [Matrix.rank_transpose_mul_self]
  simpa using R.rank_le_card_height

/-- Section 9: an annihilated Gram vector annihilates the incidence matrix itself. -/
theorem alternating_balance_from_gram (M : Matrix (Fin 27) (Fin 6) ℝ)
    (z : Fin 6 → ℝ) (h : (Mᵀ * M) *ᵥ z = 0) : M *ᵥ z = 0 :=
  (gram_kernel_iff M z).mp h

/-- Section 3: a zero vector in a lower principal block of a PSD matrix
extends by zero to a kernel vector of the full matrix. The converse is also proved. -/
theorem psd_lower_block_kernel_iff
    (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hP : (Matrix.fromBlocks A B C D).PosSemidef) (y : n → ℝ) :
    (Matrix.fromBlocks A B C D) *ᵥ Sum.elim (0 : m → ℝ) y = 0 ↔ D *ᵥ y = 0 := by
  let v : m ⊕ n → ℝ := Sum.elim 0 y
  have hquad : star v ⬝ᵥ ((Matrix.fromBlocks A B C D) *ᵥ v) =
      star y ⬝ᵥ (D *ᵥ y) := by
    simp [v, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  constructor
  · intro h
    have hi := congrArg (fun f : m ⊕ n → ℝ => f ∘ Sum.inr) h
    simpa [Matrix.fromBlocks_mulVec] using hi
  · intro h
    apply (hP.dotProduct_mulVec_zero_iff v).mp
    rw [hquad, h]
    simp

omit [Fintype m] [Fintype n] in
/-- A lower PSD principal block is itself PSD, with no invertibility assumptions. -/
theorem psd_lower_block
    (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hP : (Matrix.fromBlocks A B C D).PosSemidef) : D.PosSemidef := by
  have h := hP.submatrix Sum.inr
  have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inr Sum.inr = D := by
    ext i j
    rfl
  rwa [heq] at h

/-- Coordinate projection onto the first summand. -/
def leftProjection : ((m ⊕ n) → ℝ) →ₗ[ℝ] (m → ℝ) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel of a PSD principal block is linearly equivalent to the full
kernel supported on the corresponding coordinates. This formalizes the
kernel-support identification rather than merely its dimension. -/
def psd_lower_kernel_equiv
    (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hP : (Matrix.fromBlocks A B C D).PosSemidef) :
    LinearMap.ker D.mulVecLin ≃ₗ[ℝ]
      ↥(LinearMap.ker (Matrix.fromBlocks A B C D).mulVecLin ⊓
        LinearMap.ker (leftProjection (m := m) (n := n))) where
  toFun y := ⟨Sum.elim (0 : m → ℝ) (y : n → ℝ), by
    constructor
    · change (Matrix.fromBlocks A B C D) *ᵥ Sum.elim 0 (y : n → ℝ) = 0
      exact (psd_lower_block_kernel_iff A B C D hP y).mpr y.property
    · change (fun i : m => (Sum.elim (0 : m → ℝ) (y : n → ℝ)) (Sum.inl i)) = 0
      rfl⟩
  invFun x := ⟨(x : m ⊕ n → ℝ) ∘ Sum.inr, by
    have hx0 : (x : m ⊕ n → ℝ) = Sum.elim (0 : m → ℝ)
        ((x : m ⊕ n → ℝ) ∘ Sum.inr) := by
      funext i
      cases i with
      | inl i => exact congrFun x.property.2 i
      | inr j => rfl
    have hxP : (Matrix.fromBlocks A B C D) *ᵥ (x : m ⊕ n → ℝ) = 0 := x.property.1
    rw [hx0] at hxP
    exact (psd_lower_block_kernel_iff A B C D hP _).mp hxP⟩
  left_inv y := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact (congrFun x.property.2 i).symm
    | inr j => rfl
  map_add' x y := by
    apply Subtype.ext
    funext i
    cases i <;> simp
  map_smul' c x := by
    apply Subtype.ext
    funext i
    cases i <;> simp

/-- Grassmann's formula together with orthogonal complementation supplies
the dimension mechanism in Section 3. -/
theorem complementary_intersection_dimensions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    Module.finrank ℝ ↥(U ⊓ V) + Module.finrank ℝ E =
      Module.finrank ℝ U + Module.finrank ℝ V +
        Module.finrank ℝ ↥(Uᗮ ⊓ Vᗮ) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U V
  have horth := (U ⊔ V).finrank_add_finrank_orthogonal
  rw [← Submodule.inf_orthogonal] at horth
  omega

/-- Section 3 rank transfer, with its exact remaining geometric interface:
the two kernel equivalences must be constructed from the quotient projectors.
Unlike `lower_block_rank_le_five`, the rank identity is a conclusion here. -/
theorem rank_transfer_of_kernel_equivalences
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E)
    (hE : Module.finrank ℝ E = 33)
    (hU : Module.finrank ℝ U = 24)
    (hV : Module.finrank ℝ V = 27)
    (H : Matrix (Fin 27) (Fin 27) ℝ)
    (K : Matrix (Fin 6) (Fin 6) ℝ)
    (eH : LinearMap.ker H.mulVecLin ≃ₗ[ℝ] ↥(U ⊓ V))
    (eK : LinearMap.ker K.mulVecLin ≃ₗ[ℝ] ↥(Uᗮ ⊓ Vᗮ)) :
    H.rank = 3 + K.rank := by
  have hdim := complementary_intersection_dimensions U V
  rw [hE, hU, hV] at hdim
  have hH : H.rank + Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 27 := by
    simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hK : K.rank + Module.finrank ℝ (LinearMap.ker K.mulVecLin) = 6 := by
    simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [eH.finrank_eq] at hH
  rw [eK.finrank_eq] at hK
  omega

/-- The singularity conclusion from the rank-transfer formula is exact arithmetic;
the formula itself must still be supplied by the missing dimension bridge. -/
theorem lower_block_rank_le_five
    (H : Matrix (Fin 27) (Fin 27) ℝ)
    (K : Matrix (Fin 6) (Fin 6) ℝ)
    (hH : H.rank ≤ 8) (htransfer : H.rank = 3 + K.rank) :
    K.rank ≤ 5 := by
  omega

end FloodT27Matrices
