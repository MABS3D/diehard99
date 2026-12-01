/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodT27Matrices
import FloodQuotientProjectors

/-!
The rank transfer for the actual t = 27 quotient.  The proof restricts the
right-coordinate projection to the range of the spectral projector P₃.
Its kernel is the kernel of the upper Gram block; its image has the rank
of the lower principal projector block, by the Gram rank identity.
-/

namespace FloodT27RankTransfer

open Matrix
open scoped BigOperators

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def rightProjection : ((m ⊕ n) → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun v := v ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem psd_upper_kernel_iff (G : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (hG : G.PosSemidef) (x : m → ℝ) :
    G *ᵥ Sum.elim x (0 : n → ℝ) = 0 ↔
      (G.submatrix Sum.inl Sum.inl) *ᵥ x = 0 := by
  have hblock : G = fromBlocks (G.submatrix Sum.inl Sum.inl)
      (G.submatrix Sum.inl Sum.inr) (G.submatrix Sum.inr Sum.inl)
      (G.submatrix Sum.inr Sum.inr) := by
    ext i j
    cases i <;> cases j <;> rfl
  constructor
  · intro h
    have hi := congrArg (fun f : m ⊕ n → ℝ => f ∘ Sum.inl) h
    rw [hblock] at hi
    simpa [Matrix.fromBlocks_mulVec] using hi
  · intro h
    apply (hG.dotProduct_mulVec_zero_iff (Sum.elim x 0)).mp
    rw [hblock]
    simp [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, h]

noncomputable def upperKernelEquiv
    (G P : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (hG : G.PosSemidef)
    (hker : LinearMap.ker G.mulVecLin = LinearMap.range P.mulVecLin) :
    LinearMap.ker (G.submatrix Sum.inl Sum.inl).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker ((rightProjection (m := m) (n := n)).domRestrict
        (LinearMap.range P.mulVecLin)) where
  toFun x := ⟨⟨Sum.elim (x : m → ℝ) (0 : n → ℝ), by
    rw [← hker]
    exact (psd_upper_kernel_iff G hG x).mpr x.property⟩, by
      change (fun j : n => (Sum.elim (x : m → ℝ) (0 : n → ℝ)) (Sum.inr j)) = 0
      rfl⟩
  invFun y := ⟨(y.val.val : m ⊕ n → ℝ) ∘ Sum.inl, by
    have hy0 : y.val.val = Sum.elim (y.val.val ∘ Sum.inl) (0 : n → ℝ) := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact congrFun y.property j
    have hyG : G *ᵥ y.val.val = 0 := by
      change y.val.val ∈ LinearMap.ker G.mulVecLin
      rw [hker]
      exact y.val.property
    rw [hy0] at hyG
    exact (psd_upper_kernel_iff G hG _).mp hyG⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact (congrFun y.property j).symm
  map_add' x y := by apply Subtype.ext; apply Subtype.ext; ext i; cases i <;> simp
  map_smul' c x := by apply Subtype.ext; apply Subtype.ext; ext i; cases i <;> simp

theorem lower_rows_gram (P : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (hsym : P.IsSymm) (hid : IsIdempotentElem P) :
    (P.submatrix Sum.inr id) * (P.submatrix Sum.inr id)ᵀ =
      P.submatrix Sum.inr Sum.inr := by
  ext i j
  change (∑ k, P (Sum.inr i) k * P (Sum.inr j) k) = P (Sum.inr i) (Sum.inr j)
  calc
    _ = ∑ k, P (Sum.inr i) k * P k (Sum.inr j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hsym.apply k (Sum.inr j)]
    _ = (P * P) (Sum.inr i) (Sum.inr j) := rfl
    _ = _ := congrFun (congrFun hid.eq (Sum.inr i)) (Sum.inr j)

theorem projection_range_eq_lower_rows (P : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    LinearMap.range ((rightProjection (m := m) (n := n)).domRestrict
      (LinearMap.range P.mulVecLin)) =
      LinearMap.range (P.submatrix Sum.inr id).mulVecLin := by
  ext y
  constructor
  · rintro ⟨⟨v, ⟨x, rfl⟩⟩, rfl⟩
    refine ⟨x, ?_⟩
    rfl
  · rintro ⟨x, rfl⟩
    exact ⟨⟨P.mulVecLin x, ⟨x, rfl⟩⟩, rfl⟩

/-- The actual kernel and image identifications yield the rank relation.
No equivalences or rank-transfer formula are assumed as extra input. -/
theorem principal_rank_identity
    (G P : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (hG : G.PosSemidef) (hsym : P.IsSymm) (hid : IsIdempotentElem P)
    (hker : LinearMap.ker G.mulVecLin = LinearMap.range P.mulVecLin) :
    (G.submatrix Sum.inl Sum.inl).rank + P.rank =
      Fintype.card m + (P.submatrix Sum.inr Sum.inr).rank := by
  have hnull := LinearMap.finrank_range_add_finrank_ker
    ((rightProjection (m := m) (n := n)).domRestrict (LinearMap.range P.mulVecLin))
  rw [projection_range_eq_lower_rows] at hnull
  have hrank : (P.submatrix Sum.inr id).rank = (P.submatrix Sum.inr Sum.inr).rank := by
    rw [← lower_rows_gram P hsym hid, Matrix.rank_self_mul_transpose]
  change (P.submatrix Sum.inr id).rank + _ = P.rank at hnull
  rw [hrank, ← (upperKernelEquiv G P hG hker).finrank_eq] at hnull
  have hupper := LinearMap.finrank_range_add_finrank_ker
    (G.submatrix Sum.inl Sum.inl).mulVecLin
  change (G.submatrix Sum.inl Sum.inl).rank + _ = _ at hupper
  simp only [Module.finrank_pi] at hupper
  omega

end FloodT27RankTransfer
