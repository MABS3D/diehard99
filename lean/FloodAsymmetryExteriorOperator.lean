/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import FloodAsymmetryRootFrame
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

section

/-!
# Rank after eliminating triangles through a common vertex

The principal block of the mod-seven Gram matrix on a root and selected
partner pairs has full rank when the number of pairs is nonzero modulo seven.
The common exterior has constant contact with this block.
-/

namespace FloodAsymmetrySharedTriangles

open Matrix
open scoped BigOperators

noncomputable section

/-- A block diagonal matrix has the sum of the ranks of its diagonal blocks. -/
theorem rank_block_diagonal {K P W : Type*} [Field K] [Fintype P] [Fintype W]
    (D : Matrix P P K) (E : Matrix W W K) :
    (fromBlocks D 0 0 E).rank = D.rank + E.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow P W K K
  have h : e.toLinearMap.comp (fromBlocks D 0 0 E).mulVecLin =
      (D.mulVecLin.prodMap E.mulVecLin).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext i <;> simp [e, fromBlocks_mulVec, LinearMap.prodMap_apply] <;> rfl
  let f := D.mulVecLin.range.subtype.prodMap E.mulVecLin.range.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy))
      (Subtype.ext (congrArg Prod.snd hxy))
  unfold Matrix.rank
  rw [← e.finrank_map_eq, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    LinearMap.range_prodMap]
  have hRange : f.range = D.mulVecLin.range.prod E.mulVecLin.range := by
    dsimp only [f]
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  have hRank := LinearMap.finrank_range_of_inj hf
  rw [hRange, Module.finrank_prod] at hRank
  exact hRank

theorem rank_eliminate_block
    {K P W : Type*} [Field K] [Fintype P] [Fintype W]
    [DecidableEq P] [DecidableEq W]
    (D : Matrix P P K) (C X : Matrix P W K) (E : Matrix W W K)
    (hSymm : Dᵀ = D) (hContact : D * X = C) :
    D.rank + (E - Cᵀ * X).rank ≤ (fromBlocks D C Cᵀ E).rank := by
  let F : Matrix (P ⊕ W) (P ⊕ W) K := fromBlocks 1 (-X) 0 1
  have hLeft : Xᵀ * D = Cᵀ := by
    rw [← hContact, transpose_mul, hSymm]
  have hRightElim : fromBlocks D C Cᵀ E * F = fromBlocks D 0 Cᵀ (E - Cᵀ * X) := by
    simp [F, fromBlocks_multiply, hContact, sub_eq_add_neg, add_comm]
  have hBoth : Fᵀ * (fromBlocks D C Cᵀ E * F) =
      fromBlocks D 0 0 (E - Cᵀ * X) := by
    rw [hRightElim]
    simp [F, fromBlocks_transpose, fromBlocks_multiply, hLeft]
  rw [← rank_block_diagonal, ← hBoth]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

abbrev K := ZMod 7
abbrev TriangleRoots (P : Type*) := Option (P × Bool)

def partner {P : Type*} (p : P × Bool) : P × Bool := (p.1, !p.2)

@[simp] theorem partner_partner {P : Type*} (p : P × Bool) : partner (partner p) = p := by
  cases p
  simp [partner]

theorem partner_ne {P : Type*} (p : P × Bool) : partner p ≠ p := by
  intro h
  have hb := congrArg Prod.snd h
  cases p.2 <;> simp [partner, *] at hb

variable {P : Type*} [Fintype P] [DecidableEq P]

private def rootBlock : Matrix (TriangleRoots P) (TriangleRoots P) K :=
  of fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ | some _, none => 3
    | some p, some q => 4 - (if p = q then 4 else 0) - (if partner p = q then 1 else 0)

private theorem rootBlock_mulVec_center (x : TriangleRoots P → K) :
    (rootBlock *ᵥ x) none = 3 * ∑ p : P × Bool, x (some p) := by
  simp [mulVec, dotProduct, rootBlock, Fintype.sum_option, Finset.mul_sum]

private theorem rootBlock_mulVec_leaf (x : TriangleRoots P → K) (p : P × Bool) :
    (rootBlock *ᵥ x) (some p) =
      3 * x none + 4 * (∑ q : P × Bool, x (some q)) - 4 * x (some p) -
        x (some (partner p)) := by
  simp [mulVec, dotProduct, rootBlock, Fintype.sum_option, sub_mul, ite_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  ring

private theorem rootBlock_mulVec_injective (hk : (Fintype.card P : K) ≠ 0) :
    Function.Injective ((rootBlock : Matrix (TriangleRoots P) (TriangleRoots P) K).mulVecLin) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hZero : (rootBlock *ᵥ x) = 0 := LinearMap.mem_ker.mp hx
  have hSum : (∑ p : P × Bool, x (some p)) = 0 := by
    have hCenter := congrFun hZero none
    rw [rootBlock_mulVec_center] at hCenter
    exact (mul_eq_zero.mp hCenter).resolve_left (by decide)
  have hLeaf (p : P × Bool) :
      3 * x none - 4 * x (some p) - x (some (partner p)) = 0 := by
    simpa [rootBlock_mulVec_leaf, hSum] using congrFun hZero (some p)
  have hLeafValue (p : P × Bool) : x (some p) = 2 * x none := by
    have hp := hLeaf p
    have hq := hLeaf (partner p)
    rw [partner_partner] at hq
    have hDifference : (3 : K) * (x (some (partner p)) - x (some p)) = 0 := by
      linear_combination hp - hq
    have hPair := sub_eq_zero.mp ((mul_eq_zero.mp hDifference).resolve_left (by decide))
    rw [hPair] at hp
    have hFive : (5 : K) * (x (some p) - 2 * x none) = 0 := by
      calc
        _ = 4 * x (some p) + x (some p) - 3 * x none := by
          rw [mul_sub, ← mul_assoc, show (5 : K) * 2 = 3 by decide]
          ring
        _ = 0 := by linear_combination -hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFive).resolve_left (by decide))
  have hSumValue : (∑ p : P × Bool, x (some p)) = 4 * (Fintype.card P : K) * x none := by
    simp only [hLeafValue, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hCenter : x none = 0 := by
    rw [hSumValue] at hSum
    exact (mul_eq_zero.mp hSum).resolve_left (mul_ne_zero (by decide) hk)
  funext i
  cases i with
  | none => exact hCenter
  | some p => simp [hLeafValue, hCenter]

private theorem rootBlock_rank (hk : (Fintype.card P : K) ≠ 0) :
    (rootBlock : Matrix (TriangleRoots P) (TriangleRoots P) K).rank =
      1 + 2 * Fintype.card P := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (rootBlock_mulVec_injective hk),
    Module.finrank_pi, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
  omega

private def contactVector (P : Type*) [Fintype P] : TriangleRoots P → K
  | none => 5 - 2 / (Fintype.card P : K)
  | some _ => 3 / (Fintype.card P : K)

omit [DecidableEq P] in
private theorem sum_contactVector_leaves (hk : (Fintype.card P : K) ≠ 0) :
    (∑ p : P × Bool, contactVector P (some p)) = 6 := by
  let k : K := Fintype.card P
  calc
    _ = (2 * k) * (3 / k) := by
      simp [contactVector, Finset.sum_const, nsmul_eq_mul, k, mul_comm]
    _ = 6 * (k / k) := by ring
    _ = 6 := by rw [div_self hk, mul_one]

private theorem rootBlock_contactVector (hk : (Fintype.card P : K) ≠ 0)
    (i : TriangleRoots P) : (rootBlock *ᵥ contactVector P) i = 4 := by
  cases i with
  | none =>
      rw [rootBlock_mulVec_center, sum_contactVector_leaves hk]
      decide
  | some p =>
      rw [rootBlock_mulVec_leaf, sum_contactVector_leaves hk]
      simp only [contactVector]
      calc
        _ = 39 - 21 / (Fintype.card P : K) := by ring
        _ = 4 := by rw [show (21 : K) = 0 by decide, zero_div, sub_zero]; decide

omit [DecidableEq P] in
private theorem constant_contact_correction (hk : (Fintype.card P : K) ≠ 0) :
    (∑ i : TriangleRoots P, 4 * contactVector P i) = 2 - 1 / (Fintype.card P : K) := by
  rw [← Finset.mul_sum, Fintype.sum_option, sum_contactVector_leaves hk]
  simp only [contactVector]
  calc
    _ = 44 - 8 / (Fintype.card P : K) := by ring
    _ = _ := by rw [show (44 : K) = 2 by decide, show (8 : K) = 1 by decide]

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mod-seven Gram matrix of a hypothetical Conway graph. -/
def gram : Matrix V V K :=
  (3 : K) • 1 - G.adjMatrix K + of (fun _ _ => 4)

/-- Seidel convention used in the asymmetry project. -/
def seidel : Matrix V V K :=
  (2 : K) • G.adjMatrix K - of (fun _ _ => 1) + 1

omit [Fintype V] in
theorem gram_entry (u v : V) :
    gram G u v = if u = v then 0 else if G.Adj u v then 3 else 4 := by
  by_cases huv : u = v
  · subst v
    simp [gram, SimpleGraph.adjMatrix_apply]
    decide
  · by_cases hadj : G.Adj u v
    · simp [gram, SimpleGraph.adjMatrix_apply, huv, hadj]
      decide
    · simp [gram, SimpleGraph.adjMatrix_apply, huv, hadj]

omit [Fintype V] in
theorem gram_transpose : (gram G)ᵀ = gram G := by
  simp [gram, transpose_add, transpose_sub, transpose_smul, G.transpose_adjMatrix]
  rfl

theorem seidel_rank_eq_gram_rank : (seidel G).rank = (gram G).rank := by
  have hSeidel : seidel G = (-2 : K) • gram G := by
    ext u v
    rw [Matrix.smul_apply, gram_entry]
    by_cases huv : u = v
    · subst v
      simp [seidel, SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj u v <;> simp [seidel, SimpleGraph.adjMatrix_apply, huv, hadj] <;> decide
  have hLinear : ((-2 : K) • gram G).mulVecLin = (-2 : K) • (gram G).mulVecLin := by
    apply LinearMap.ext
    intro x
    simp
  rw [hSeidel, Matrix.rank, Matrix.rank, hLinear, LinearMap.range_smul _ _ (by decide)]

/-- Vertices distinct from and nonadjacent to every selected root. -/
def sharedExterior (roots : TriangleRoots P ↪ V) : Finset V :=
  Finset.univ.filter (fun v => ∀ i, roots i ≠ v ∧ ¬ G.Adj (roots i) v)

omit [DecidableEq P] in
@[simp] theorem mem_sharedExterior (roots : TriangleRoots P ↪ V) {v : V} :
    v ∈ sharedExterior G roots ↔ ∀ i, roots i ≠ v ∧ ¬ G.Adj (roots i) v := by
  simp [sharedExterior]

/-- The exterior adjacency block subtracted from three times the identity,
with a constant added to every entry. -/
def exteriorMatrix (roots : TriangleRoots P ↪ V) (c : K) :
    Matrix ↥(sharedExterior G roots) ↥(sharedExterior G roots) K :=
  (3 : K) • 1 - (G.adjMatrix K).submatrix Subtype.val Subtype.val + of (fun _ _ => c)

omit [Fintype P] [DecidableEq P] in
/-- Two selected leaves are adjacent exactly when they are partners. -/
theorem leaves_adj_iff_partner (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (p q : P × Bool) :
    G.Adj (roots (some p)) (roots (some q)) ↔ partner p = q := by
  constructor
  · intro hAdj
    exact Option.some.inj (roots.injective
      (FloodGraphFoundation.adjacent_common_unique G hG (hCenter p)
        (hCenter (partner p)) (hPartner p) (hCenter q) hAdj))
  · rintro rfl
    exact hPartner p

omit [Fintype P] in
private theorem gram_on_roots (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    (gram G).submatrix roots roots = rootBlock := by
  ext i j
  rw [submatrix_apply, gram_entry]
  cases i with
  | none =>
      cases j with
      | none => simp [rootBlock]
      | some q => simp [rootBlock, roots.injective.eq_iff, hCenter q]
  | some p =>
      cases j with
      | none => simp [rootBlock, roots.injective.eq_iff, (hCenter p).symm]
      | some q =>
          by_cases hpq : p = q
          · subst q
            simp [rootBlock, partner_ne]
          · have hAdj := leaves_adj_iff_partner G hG roots hCenter hPartner p q
            by_cases hMate : partner p = q
            · simp [rootBlock, roots.injective.eq_iff, hpq, hMate, hAdj.mpr hMate]
              decide
            · have hNot : ¬ G.Adj (roots (some p)) (roots (some q)) := fun h => hMate (hAdj.mp h)
              simp [rootBlock, roots.injective.eq_iff, hpq, hMate, hNot]

/-- Coordinates on the selected triangles together with their common exterior. -/
def triangleExteriorFrame (roots : TriangleRoots P ↪ V) :
    TriangleRoots P ⊕ ↥(sharedExterior G roots) → V :=
  Sum.elim roots Subtype.val

private def exteriorContacts (roots : TriangleRoots P ↪ V) :
    Matrix (TriangleRoots P) ↥(sharedExterior G roots) K := of (fun _ _ => 4)

private def exteriorContactSolution (roots : TriangleRoots P ↪ V) :
    Matrix (TriangleRoots P) ↥(sharedExterior G roots) K := of (fun i _ => contactVector P i)

private theorem gram_on_triangleExteriorFrame (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    (gram G).submatrix (triangleExteriorFrame G roots) (triangleExteriorFrame G roots) =
      fromBlocks rootBlock (exteriorContacts G roots) (exteriorContacts G roots)ᵀ
        ((gram G).submatrix Subtype.val Subtype.val) := by
  have hRoots := gram_on_roots G hG roots hCenter hPartner
  have hUpper (i : TriangleRoots P) (w : ↥(sharedExterior G roots)) : gram G (roots i) w = 4 := by
    obtain ⟨hne, hnot⟩ := (mem_sharedExterior G roots).mp w.property i
    simp [gram_entry, hne, hnot]
  ext i j
  cases i <;> cases j
  · exact congrFun (congrFun hRoots _) _
  · exact hUpper _ _
  · rw [← gram_transpose G]
    exact hUpper _ _
  · rfl

private theorem rootBlock_mul_exteriorContactSolution (roots : TriangleRoots P ↪ V)
    (hk : (Fintype.card P : K) ≠ 0) :
    rootBlock * exteriorContactSolution G roots = exteriorContacts G roots := by
  ext i w
  exact rootBlock_contactVector hk i

omit [DecidableEq P] in
private theorem gram_exterior_schur (roots : TriangleRoots P ↪ V)
    (hk : (Fintype.card P : K) ≠ 0) :
    (gram G).submatrix Subtype.val Subtype.val -
        (exteriorContacts G roots)ᵀ * exteriorContactSolution G roots =
      exteriorMatrix G roots (2 + 1 / (Fintype.card P : K)) := by
  let W := ↥(sharedExterior G roots)
  have hCorrection : (exteriorContacts G roots)ᵀ * exteriorContactSolution G roots =
      of (fun _ _ => 2 - 1 / (Fintype.card P : K)) := by
    ext w u
    exact constant_contact_correction hk
  rw [hCorrection]
  ext w u
  change
    (3 : K) * (1 : Matrix V V K) w.val u.val - G.adjMatrix K w.val u.val + 4 -
        (2 - 1 / (Fintype.card P : K)) =
      3 * (1 : Matrix W W K) w u - G.adjMatrix K w.val u.val +
        (2 + 1 / (Fintype.card P : K))
  rw [show (1 : Matrix V V K) w.val u.val = (1 : Matrix W W K) w u by
    simp [Matrix.one_apply]]
  ring

theorem shared_exterior_rank_le_frame (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hk : (Fintype.card P : K) ≠ 0) :
    (1 + 2 * Fintype.card P) +
      (exteriorMatrix G roots (2 + 1 / (Fintype.card P : K))).rank ≤
      ((gram G).submatrix (triangleExteriorFrame G roots) (triangleExteriorFrame G roots)).rank := by
  have hSymm : (rootBlock : Matrix (TriangleRoots P) (TriangleRoots P) K)ᵀ = rootBlock := by
    rw [← gram_on_roots G hG roots hCenter hPartner, transpose_submatrix, gram_transpose]
  rw [gram_on_triangleExteriorFrame G hG roots hCenter hPartner, ← rootBlock_rank hk,
    ← gram_exterior_schur G roots hk]
  exact rank_eliminate_block _ _ _ _ hSymm (rootBlock_mul_exteriorContactSolution G roots hk)

/-- Eliminating the root and its selected triangles leaves a constant correction
on the common exterior. The size of the eliminated block is paid in the
rank of the whole graph. -/
theorem shared_exterior_rank_le (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hk : (Fintype.card P : K) ≠ 0) :
    (1 + 2 * Fintype.card P) +
      (exteriorMatrix G roots (2 + 1 / (Fintype.card P : K))).rank ≤ (seidel G).rank := by
  rw [seidel_rank_eq_gram_rank]
  exact (shared_exterior_rank_le_frame G hG roots hCenter hPartner hk).trans
    (rank_submatrix_le _ _ _)

/-- Insert exterior coefficients in the frame and compensate their contact
with the eliminated vertices. -/
def compensatedExterior (roots : TriangleRoots P ↪ V)
    : (↥(sharedExterior G roots) → K) →ₗ[K] (TriangleRoots P ⊕ ↥(sharedExterior G roots) → K) where
  toFun x := Sum.elim (-(exteriorContactSolution G roots *ᵥ x)) x
  map_add' x y := by
    funext i
    cases i with
    | inl i =>
        change (-(exteriorContactSolution G roots *ᵥ (x + y))) i =
          (-(exteriorContactSolution G roots *ᵥ x) + -(exteriorContactSolution G roots *ᵥ y)) i
        rw [mulVec_add, neg_add]
    | inr w => rfl
  map_smul' c x := by
    funext i
    cases i with
    | inl i =>
        change (-(exteriorContactSolution G roots *ᵥ (c • x))) i =
          (c • -(exteriorContactSolution G roots *ᵥ x)) i
        rw [mulVec_smul, smul_neg]
    | inr w => rfl

omit [DecidableEq P] in
theorem compensatedExterior_inl (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) (i : TriangleRoots P) :
    compensatedExterior G roots x (Sum.inl i) = -(contactVector P i * ∑ w, x w) := by
  simp [compensatedExterior, exteriorContactSolution, mulVec, dotProduct, Finset.mul_sum]

omit [DecidableEq P] in
@[simp] theorem compensatedExterior_inr (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) (w : ↥(sharedExterior G roots)) :
    compensatedExterior G roots x (Sum.inr w) = x w := rfl

theorem gram_frame_mulVec_compensatedExterior (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hk : (Fintype.card P : K) ≠ 0) (x : ↥(sharedExterior G roots) → K) :
    ((gram G).submatrix (triangleExteriorFrame G roots) (triangleExteriorFrame G roots)) *ᵥ
      compensatedExterior G roots x =
        Sum.elim (0 : TriangleRoots P → K) (exteriorMatrix G roots (2 + 1 / (Fintype.card P : K)) *ᵥ x) := by
  rw [gram_on_triangleExteriorFrame G hG roots hCenter hPartner, fromBlocks_mulVec]
  simp only [compensatedExterior, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg,
    mulVec_mulVec, rootBlock_mul_exteriorContactSolution G roots hk, neg_add_cancel]
  rw [add_comm (-(((exteriorContacts G roots)ᵀ * exteriorContactSolution G roots) *ᵥ x)),
    ← sub_eq_add_neg, ← sub_mulVec, gram_exterior_schur G roots hk]

private theorem two_triangle_correction : (2 : K) + 1 / (Fintype.card (Fin 2) : K) = -1 := by
  have hInv : (1 : K) / 2 = 4 := (div_eq_iff (by decide)).mpr (by decide)
  rw [show (Fintype.card (Fin 2) : K) = 2 by simp, hInv]
  decide

theorem two_triangles_rank_le_frame (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    5 + (exteriorMatrix G roots (-1)).rank ≤
      ((gram G).submatrix (triangleExteriorFrame G roots) (triangleExteriorFrame G roots)).rank := by
  have h := shared_exterior_rank_le_frame G hG roots hCenter hPartner (by rw [Fintype.card_fin]; decide)
  rw [two_triangle_correction] at h
  simpa using h

theorem two_triangles_frame_mulVec_compensatedExterior (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (x : ↥(sharedExterior G roots) → K) :
    ((gram G).submatrix (triangleExteriorFrame G roots) (triangleExteriorFrame G roots)) *ᵥ
      compensatedExterior G roots x =
        Sum.elim (0 : TriangleRoots (Fin 2) → K) (exteriorMatrix G roots (-1) *ᵥ x) := by
  simpa only [two_triangle_correction] using gram_frame_mulVec_compensatedExterior G hG roots
    hCenter hPartner (by rw [Fintype.card_fin]; decide) x

omit [DecidableEq P] in
private theorem gram_columns_compensatedExterior_apply (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) (v : V) :
    (((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ compensatedExterior G roots x) v =
      (∑ w : ↥(sharedExterior G roots), gram G v w.val * x w) -
        (∑ i, gram G v (roots i) * contactVector P i) * ∑ w, x w := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, submatrix_apply, id_eq,
    triangleExteriorFrame, Sum.elim_inl, Sum.elim_inr, compensatedExterior_inl,
    compensatedExterior_inr, mul_neg]
  rw [Finset.sum_neg_distrib]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

omit [DecidableEq P] in
theorem gram_columns_compensatedExterior_of_sum_zero (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) (hSum : (∑ w, x w) = 0) :
    ((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ compensatedExterior G roots x =
      ((gram G).submatrix id Subtype.val) *ᵥ x := by
  funext v
  rw [gram_columns_compensatedExterior_apply, hSum, mul_zero, sub_zero]
  rfl

private theorem two_triangle_contact_center : contactVector (Fin 2) none = 4 := by
  simp only [contactVector]
  rw [show (Fintype.card (Fin 2) : K) = 2 by simp, div_self (by decide : (2 : K) ≠ 0)]
  decide

private theorem two_triangle_contact_leaf (p : Fin 2 × Bool) :
    contactVector (Fin 2) (some p) = 5 := by
  simp only [contactVector]
  rw [show (Fintype.card (Fin 2) : K) = 2 by simp]
  exact (div_eq_iff (by decide)).mpr (by decide)

/-- A leaf of an unselected triangle detects the sum of coefficients
on exterior vertices that also avoid that leaf. -/
theorem two_triangles_compensatedExterior_at_another_leaf
    (roots : TriangleRoots (Fin 2) ↪ V) (x : ↥(sharedExterior G roots) → K) (v : V)
    (hCenter : G.Adj v (roots none))
    (hLeaf : ∀ p, v ≠ roots (some p) ∧ ¬G.Adj v (roots (some p)))
    (hExterior : ∀ w, x w ≠ 0 → v ≠ w.val ∧ ¬G.Adj v w.val) :
    (((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ compensatedExterior G roots x) v =
      3 * ∑ w, x w := by
  have hRootEntry : gram G v (roots none) = 3 := by simp [gram_entry, hCenter.ne, hCenter]
  have hLeafEntry (p : Fin 2 × Bool) : gram G v (roots (some p)) = 4 := by
    simp [gram_entry, (hLeaf p).1, (hLeaf p).2]
  have hContact : (∑ i, gram G v (roots i) * contactVector (Fin 2) i) = 1 := by
    rw [Fintype.sum_option, hRootEntry]
    simp_rw [hLeafEntry]
    rw [← Finset.mul_sum, sum_contactVector_leaves (by rw [Fintype.card_fin]; decide)]
    rw [two_triangle_contact_center]
    decide
  have hOutside : (∑ w : ↥(sharedExterior G roots), gram G v w.val * x w) = 4 * ∑ w, x w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : x w = 0
    · rw [h, mul_zero, mul_zero]
    · simp [gram_entry, (hExterior w h).1, (hExterior w h).2]
  rw [gram_columns_compensatedExterior_apply, hContact, hOutside]
  ring

/-- At an exterior vertex meeting just one selected leaf, the compensation
term in the global equations vanishes in characteristic seven. -/
theorem two_triangles_compensatedExterior_at_single_contact
    (roots : TriangleRoots (Fin 2) ↪ V) (x : ↥(sharedExterior G roots) → K) (v : V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hOutside : v ≠ roots none ∧ ¬G.Adj v (roots none))
    (hSingle : ∃! p : Fin 2 × Bool, G.Adj v (roots (some p))) :
    (((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ compensatedExterior G roots x) v =
      ∑ w : ↥(sharedExterior G roots), gram G v w.val * x w := by
  classical
  obtain ⟨p, hp, hUnique⟩ := hSingle
  have hRootEntry : gram G v (roots none) = 4 := by simp [gram_entry, hOutside.1, hOutside.2]
  have hLeafEntry (q : Fin 2 × Bool) :
      gram G v (roots (some q)) = 4 - (if q = p then 1 else 0) := by
    have hne : v ≠ roots (some q) := fun he => hOutside.2 (he.symm ▸ (hCenter q).symm)
    by_cases he : q = p
    · subst q
      simp only [gram_entry, hne, if_false, hp, if_true]
      decide
    · have hNot : ¬ G.Adj v (roots (some q)) := fun hadj => he (hUnique q hadj)
      simp [gram_entry, hne, he, hNot]
  have hContact : (∑ i, gram G v (roots i) * contactVector (Fin 2) i) = 0 := by
    rw [Fintype.sum_option, hRootEntry, two_triangle_contact_center]
    simp_rw [hLeafEntry, two_triangle_contact_leaf, sub_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    decide
  rw [gram_columns_compensatedExterior_apply, hContact, zero_mul, sub_zero]

/-- The two triangles case has correction coefficient minus one. -/
theorem two_triangles_rank_le (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    5 + (exteriorMatrix G roots (-1)).rank ≤ (seidel G).rank := by
  rw [seidel_rank_eq_gram_rank]
  exact (two_triangles_rank_le_frame G hG roots hCenter hPartner).trans (rank_submatrix_le _ _ _)

open Finset FloodGraphFoundation FloodAsymmetryRootCount

theorem exterior_fibers_inter_card (hG : G.IsSRGWith 99 14 1 2)
    {z a b : V} (ha : G.Adj z a) (hb : G.Adj z b) (hab : a ≠ b) (hNot : ¬ G.Adj a b) :
    (fanFiber G z a ∩ fanFiber G z b).card = 1 := by
  have hSet : fanFiber G z a ∩ fanFiber G z b = (commons G a b).erase z := by
    ext w
    simp only [Finset.mem_inter, mem_fanFiber, Finset.mem_erase, mem_commons]
    constructor
    · rintro ⟨⟨⟨hz, _⟩, haw⟩, ⟨_, hbw⟩⟩
      exact ⟨hz.symm, haw, hbw⟩
    · rintro ⟨hwz, haw, hbw⟩
      have hzw : ¬ G.Adj z w := fun h =>
        hab (adjacent_common_unique G hG h ha haw.symm hb hbw.symm)
      exact ⟨⟨⟨hwz.symm, hzw⟩, haw⟩, ⟨⟨hwz.symm, hzw⟩, hbw⟩⟩
  have hMem : z ∈ commons G a b := (mem_commons G).mpr ⟨ha.symm, hb.symm⟩
  rw [hSet, card_erase_of_mem hMem, commons_card, hG.of_not_adj hab hNot]

/-- For two triangles through a vertex, common exterior vertices are the
84 vertices outside its neighbourhood minus the 44 meeting the selected pairs. -/
theorem two_triangles_exterior_card (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    (sharedExterior G roots).card = 40 := by
  let z := roots none
  let fibers (p : Fin 2 × Bool) := fanFiber G z (roots (some p))
  let touches (i : Fin 2) := (univ : Finset Bool).biUnion (fun b => fibers (i, b))
  have hClassical : @SimpleGraph.IsSRGWith V _ G (Classical.decRel G.Adj) 99 14 1 2 := by
    have hEq : (inferInstance : DecidableRel G.Adj) = Classical.decRel G.Adj :=
      Subsingleton.elim _ _
    rw [← hEq]
    exact hG
  have hFiberCard (p : Fin 2 × Bool) : (fibers p).card = 12 := by
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    exact fanFiber_card G z hClassical
      ⟨roots (some p), (SimpleGraph.mem_neighborFinset G z _).mpr (hCenter p)⟩
  have hFiberSubset (p : Fin 2 × Bool) : fibers p ⊆ exterior G z := by
    intro w hw
    exact (mem_exterior G).mpr ((mem_fanFiber G).mp hw).1
  have hDisjoint (i : Fin 2) {b d : Bool} (hbd : b ≠ d) :
      Disjoint (fibers (i, b)) (fibers (i, d)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have hOpp : d = !b := by cases b <;> cases d <;> simp_all
    have hEdge : G.Adj (roots (some (i, b))) (roots (some (i, d))) := by
      rw [hOpp]
      exact hPartner (i, b)
    obtain ⟨⟨hz, _⟩, ha⟩ := (mem_fanFiber G).mp hw
    have hb := ((mem_fanFiber G).mp hw').2
    exact hz (adjacent_common_unique G hG hEdge
      (hCenter (i, b)).symm (hCenter (i, d)).symm ha hb)
  have hTouchesCard (i : Fin 2) : (touches i).card = 24 := by
    unfold touches
    rw [Finset.card_biUnion (fun b _ d _ hbd => hDisjoint i hbd)]
    simp [hFiberCard]
  let overlaps (b : Bool × Bool) := fibers (0, b.1) ∩ fibers (1, b.2)
  have hOverlapCard (b : Bool × Bool) : (overlaps b).card = 1 := by
    have hne : roots (some (0, b.1)) ≠ roots (some (1, b.2)) := by
      intro he
      exact (show (0 : Fin 2) ≠ 1 by omega)
        (congrArg Prod.fst (Option.some.inj (roots.injective he)))
    have hNot : ¬ G.Adj (roots (some (0, b.1))) (roots (some (1, b.2))) := by
      intro ha
      have he := (leaves_adj_iff_partner G hG roots hCenter hPartner _ _).mp ha
      exact (show (0 : Fin 2) ≠ 1 by omega) (congrArg Prod.fst he)
    exact exterior_fibers_inter_card G hG (hCenter _) (hCenter _) hne hNot
  have hOverlapDisjoint : ((univ : Finset (Bool × Bool)) : Set (Bool × Bool)).PairwiseDisjoint overlaps := by
    intro b _ d _ hbd
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨h0, h1⟩ := Finset.mem_inter.mp hw
    obtain ⟨h0', h1'⟩ := Finset.mem_inter.mp hw'
    have he0 : b.1 = d.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hDisjoint 0 hne) h0 h0'
    have he1 : b.2 = d.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hDisjoint 1 hne) h1 h1'
    exact hbd (Prod.ext he0 he1)
  have hInter : touches 0 ∩ touches 1 = univ.biUnion overlaps := by
    ext w
    simp only [touches, overlaps, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
      exact ⟨(b, d), hb, hd⟩
    · rintro ⟨⟨b, d⟩, hb, hd⟩
      exact ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
  have hInterCard : (touches 0 ∩ touches 1).card = 4 := by
    rw [hInter, Finset.card_biUnion hOverlapDisjoint]
    simp [hOverlapCard]
  have hUnion : (touches 0 ∪ touches 1).card = 44 := by
    have h := Finset.card_union_add_card_inter (touches 0) (touches 1)
    rw [hInterCard, hTouchesCard, hTouchesCard] at h
    omega
  have hSubset : touches 0 ∪ touches 1 ⊆ exterior G z := by
    have hTouchSubset (i : Fin 2) : touches i ⊆ exterior G z := by
      intro w hw
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hw
      exact hFiberSubset (i, b) hb
    exact Finset.union_subset (hTouchSubset 0) (hTouchSubset 1)
  have hExterior : sharedExterior G roots = exterior G z \ (touches 0 ∪ touches 1) := by
    ext w
    simp only [mem_sharedExterior, Finset.mem_sdiff, mem_exterior, Finset.mem_union, touches,
      Finset.mem_biUnion, Finset.mem_univ, true_and, fibers, mem_fanFiber]
    constructor
    · intro h
      refine ⟨h none, ?_⟩
      rintro (⟨b, _, hb⟩ | ⟨b, _, hb⟩)
      · exact (h (some (0, b))).2 hb
      · exact (h (some (1, b))).2 hb
    · rintro ⟨hz, hNo⟩ (_ | ⟨i, b⟩)
      · exact hz
      · refine ⟨fun he => hz.2 (he ▸ hCenter (i, b)), ?_⟩
        intro hadj
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact hNo (Or.inl ⟨b, hz, hadj⟩)
        · exact hNo (Or.inr ⟨b, hz, hadj⟩)
  rw [hExterior, Finset.card_sdiff_of_subset hSubset, hUnion, exterior_card G z hClassical]

/-- A common exterior of two triangles has nullity at least 45 minus the
ambient mod-seven Seidel rank. -/
theorem two_triangles_nullity_add_rank_ge (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    45 ≤ Module.finrank K (LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin) +
      (seidel G).rank := by
  have hRank := two_triangles_rank_le G hG roots hCenter hPartner
  have h := LinearMap.finrank_range_add_finrank_ker (exteriorMatrix G roots (-1)).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_coe,
    two_triangles_exterior_card G hG roots hCenter hPartner] at h
  omega

end Graph

end

end FloodAsymmetrySharedTriangles
end

section

/-!
# Lifting local eigenvectors on a common exterior

For a symmetric matrix, the rank of a principal block controls the rank of
its columns in the full matrix. For two triangles through a common vertex,
this relates the local and global eigenspaces at eigenvalue three modulo seven.
-/

namespace FloodAsymmetryKernelLift

open Matrix Module FloodAsymmetrySharedTriangles
open scoped BigOperators

noncomputable section

private theorem finrank_comp_add_middle_ge
    {F X Y Z : Type*} [Field F]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Y]
    (a : X →ₗ[F] Y) (b : Y →ₗ[F] Z) :
    finrank F (LinearMap.range a) + finrank F (LinearMap.range b) ≤
      finrank F Y + finrank F (LinearMap.range (b.comp a)) := by
  let U := LinearMap.range a
  let bU := b.domRestrict U
  let j := U.subtype.comp (LinearMap.ker bU).subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hMap : LinearMap.range j ≤ LinearMap.ker b := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mp x.property
  have hKer := (LinearMap.finrank_range_of_inj hj).symm.le.trans
    (Submodule.finrank_mono hMap)
  have hRestricted := LinearMap.finrank_range_add_finrank_ker bU
  have hFull := LinearMap.finrank_range_add_finrank_ker b
  have hRange : LinearMap.range bU = LinearMap.range (b.comp a) := by
    rw [LinearMap.range_comp]
    exact LinearMap.range_domRestrict _ _
  rw [hRange] at hRestricted
  change _ + _ = finrank F (LinearMap.range a) at hRestricted
  omega

/-- Apply the rank inequality to the selected columns and selected rows
through the image of the symmetric matrix. -/
theorem symmetric_principal_rank_bound {F I V : Type*} [Field F]
    [Fintype I] [Fintype V] (M : Matrix V V F) (hSymm : Mᵀ = M) (f : I → V) :
    2 * (M.submatrix id f).rank ≤ M.rank + (M.submatrix f f).rank := by
  let U := M.mulVecLin.range
  let B := M.submatrix id f
  let p := LinearMap.funLeft F F f
  have hCols : B.mulVecLin.range ≤ U := by
    rw [Matrix.range_mulVecLin, show U = M.mulVecLin.range from rfl, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  let a := B.mulVecLin.codRestrict U (fun x => hCols (LinearMap.mem_range_self _ x))
  let b := p.domRestrict U
  have hA : finrank F (LinearMap.range a) = B.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [show LinearMap.ker a = LinearMap.ker B.mulVecLin from LinearMap.ker_codRestrict ..] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have hB : finrank F (LinearMap.range b) = B.rank := by
    have hRow : (M.submatrix f id).rank = B.rank := by
      rw [← rank_transpose (M.submatrix f id), transpose_submatrix, hSymm]
    rw [← hRow, Matrix.rank]
    change _ = finrank F (LinearMap.range (p.comp M.mulVecLin))
    rw [LinearMap.range_comp]
    exact congrArg (fun S : Submodule F (I → F) => finrank F S)
      (LinearMap.range_domRestrict _ _)
  have hC : b.comp a = (M.submatrix f f).mulVecLin := rfl
  have h := finrank_comp_add_middle_ge a b
  rw [hA, hB, hC] at h
  change (M.submatrix id f).rank + (M.submatrix id f).rank ≤ M.rank + (M.submatrix f f).rank at h
  simpa only [two_mul] using h

private theorem rank_with_kernel_failures_of_restriction {F I V : Type*} [Field F]
    [Fintype I] [Fintype V] (A : Matrix I I F) (B : Matrix V I F) (r : ℕ)
    (hKer : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hBudget : 2 * B.rank ≤ r + A.rank) :
    A.rank + 2 * finrank F (LinearMap.range (B.mulVecLin.domRestrict (LinearMap.ker A.mulVecLin))) ≤ r := by
  let K₀ := LinearMap.ker A.mulVecLin
  let L := B.mulVecLin.domRestrict K₀
  have hRestrictedKernel : finrank F (LinearMap.ker L) = finrank F (LinearMap.ker B.mulVecLin) := by
    rw [show L = B.mulVecLin.comp K₀.subtype from rfl, LinearMap.ker_comp]
    exact (Submodule.comapSubtypeEquivOfLe hKer).finrank_eq
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hL := LinearMap.finrank_range_add_finrank_ker L
  rw [hRestrictedKernel] at hL
  change A.rank + finrank F K₀ = _ at hA
  change B.rank + _ = _ at hB
  change _ + _ = finrank F K₀ at hL
  change A.rank + 2 * finrank F (LinearMap.range L) ≤ r
  omega

/-- Independent failures of a principal kernel vector to annihilate the
remaining rows use two units of ambient rank each. -/
theorem symmetric_principal_rank_with_kernel_failures {F I V : Type*} [Field F]
    [Fintype I] [Fintype V] (M : Matrix V V F) (hSymm : Mᵀ = M) (f : I → V) :
    let A := M.submatrix f f
    let B := M.submatrix id f
    A.rank + 2 * finrank F (LinearMap.range (B.mulVecLin.domRestrict (LinearMap.ker A.mulVecLin))) ≤
      M.rank := by
  dsimp only
  apply rank_with_kernel_failures_of_restriction _ _ _ _ (symmetric_principal_rank_bound M hSymm f)
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext i
  exact congrFun (LinearMap.mem_ker.mp hx) (f i)

/-- The same rank inequality for a symmetric form restricted by any
matrix of coefficient vectors. -/
theorem symmetric_compression_rank_bound {F I V : Type*} [Field F]
    [Fintype I] [Fintype V] (M : Matrix V V F) (hSymm : Mᵀ = M) (X : Matrix V I F) :
    2 * (M * X).rank ≤ M.rank + (Xᵀ * (M * X)).rank := by
  let B := M * X
  let U := M.mulVecLin.range
  have hCols : B.mulVecLin.range ≤ U := by
    rw [show B = M * X from rfl, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  let a := B.mulVecLin.codRestrict U (fun x => hCols (LinearMap.mem_range_self _ x))
  let b := Xᵀ.mulVecLin.domRestrict U
  have hA : finrank F a.range = B.rank := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [show a.ker = B.mulVecLin.ker from LinearMap.ker_codRestrict ..] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have hB : finrank F b.range = B.rank := by
    rw [show B.rank = (Xᵀ * M).rank by rw [← rank_transpose B, show B = M * X from rfl,
      transpose_mul, hSymm], Matrix.rank, mulVecLin_mul, LinearMap.range_comp]
    exact congrArg (fun S : Submodule F (I → F) => finrank F S) (LinearMap.range_domRestrict _ _)
  have hComp : b.comp a = (Xᵀ * B).mulVecLin := by rw [mulVecLin_mul]; rfl
  have h := finrank_comp_add_middle_ge a b
  rw [hA, hB, hComp] at h
  change B.rank + B.rank ≤ M.rank + (Xᵀ * B).rank at h
  change 2 * B.rank ≤ M.rank + (Xᵀ * B).rank
  simpa only [two_mul] using h

/-- Independent failures of a restricted kernel vector to vanish on the
ambient form use two units of rank each. -/
theorem symmetric_compression_rank_with_kernel_failures {F I V : Type*} [Field F]
    [Fintype I] [Fintype V] (M : Matrix V V F) (hSymm : Mᵀ = M) (X : Matrix V I F) :
    let B := M * X
    let A := Xᵀ * B
    A.rank + 2 * finrank F (LinearMap.range (B.mulVecLin.domRestrict (LinearMap.ker A.mulVecLin))) ≤
      M.rank := by
  dsimp only
  apply rank_with_kernel_failures_of_restriction _ _ _ _ (symmetric_compression_rank_bound M hSymm X)
  rw [mulVecLin_mul Xᵀ (M * X)]
  intro x hx
  exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero])

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency operator shifted by the eigenvalue three, with a sign
chosen to agree with the Gram matrix on vectors of sum zero. -/
def adjacencyShift : Matrix V V K := (3 : K) • 1 - G.adjMatrix K

omit [Fintype V] in
private theorem adjacencyShift_transpose : (adjacencyShift G)ᵀ = adjacencyShift G := by
  simp [adjacencyShift, transpose_sub, transpose_smul, G.transpose_adjMatrix]

theorem adjacencyShift_const (hG : G.IsSRGWith 99 14 1 2) (c : K) :
    adjacencyShift G *ᵥ Function.const V c = Function.const V (3 * c) := by
  funext v
  rw [adjacencyShift, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    G.adjMatrix_mulVec_const_apply_of_regular hG.regular]
  have h14 : (14 : K) = 0 := by decide
  simp [h14]

private theorem gram_mulVec_eq_shift (x : V → K) :
    gram G *ᵥ x = adjacencyShift G *ᵥ x + Function.const V (4 * ∑ v, x v) := by
  funext v
  simp [gram, adjacencyShift, mulVec, dotProduct, Finset.mul_sum, add_mul, Finset.sum_add_distrib]

/-- The constant direction contributes one additional dimension to the image
of the shifted adjacency. -/
theorem adjacencyShift_rank (hG : G.IsSRGWith 99 14 1 2) :
    (adjacencyShift G).rank = (seidel G).rank + 1 := by
  let U := (gram G).mulVecLin.range
  let C := K ∙ (1 : V → K)
  have hCard : (Fintype.card V : K) = 1 := by rw [hG.card]; decide
  have hSumConst (c : K) : (∑ _ : V, c) = c := by
    simp [Finset.sum_const, nsmul_eq_mul, hCard]
  have hGramOnes : gram G *ᵥ (1 : V → K) = 0 := by
    change gram G *ᵥ Function.const V 1 = 0
    rw [gram_mulVec_eq_shift, adjacencyShift_const G hG]
    simp only [Function.const_apply, hSumConst]
    funext v
    exact (show (3 : K) * 1 + 4 * 1 = 0 by decide)
  have hSum (x : V → K) : (∑ v, (gram G *ᵥ x) v) = 0 := by
    rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
      gram_transpose, hGramOnes, zero_dotProduct]
  have hSpan : U ⊔ C = (adjacencyShift G).mulVecLin.range := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨x, rfl⟩
        refine ⟨x + Function.const V (6 * ∑ v, x v), ?_⟩
        rw [map_add, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply,
          adjacencyShift_const G hG, gram_mulVec_eq_shift]
        have hScalar : (3 : K) * 6 = 4 := by decide
        simp [← mul_assoc, hScalar]
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        refine ⟨Function.const V 5, ?_⟩
        rw [mulVecLin_apply, adjacencyShift_const G hG]
        funext v
        exact (show (3 : K) * 5 = 1 by decide)
    · rintro _ ⟨x, rfl⟩
      let c := 4 * ∑ v, x v
      refine Submodule.mem_sup.mpr ⟨gram G *ᵥ x, ⟨x, rfl⟩, (-c) • 1, ?_, ?_⟩
      · exact Submodule.mem_span_singleton.mpr ⟨-c, rfl⟩
      · rw [gram_mulVec_eq_shift]
        funext v
        change (adjacencyShift G *ᵥ x) v + c + (-c) * 1 = (adjacencyShift G *ᵥ x) v
        ring
  have hDisj : Disjoint U C := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have h0 := congrArg (fun y : V → K => ∑ v, y v) hc
    change (∑ _ : V, c * 1) = ∑ v, (gram G *ᵥ x) v at h0
    rw [hSumConst, hSum, mul_one] at h0
    rw [← hc, h0, zero_smul]
  have hOnes : (1 : V → K) ≠ 0 := by
    intro h
    have h0 := congrArg (fun y : V → K => ∑ v, y v) h
    change (∑ _ : V, (1 : K)) = ∑ _ : V, (0 : K) at h0
    rw [hSumConst, hSumConst] at h0
    exact one_ne_zero h0
  rw [seidel_rank_eq_gram_rank]
  change finrank K (LinearMap.range (adjacencyShift G).mulVecLin) = finrank K U + 1
  have h := Submodule.finrank_sup_add_finrank_inf_eq U C
  rw [hSpan, hDisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hOnes] at h
  exact h

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Local coordinates whose zero extension is a global eigenvector. -/
def supportedEigenvectors (roots : TriangleRoots P ↪ V) :
    Submodule K (↥(sharedExterior G roots) → K) :=
  LinearMap.ker ((adjacencyShift G).submatrix id Subtype.val).mulVecLin

/-- Extend a vector on a finite vertex set by zero on the other vertices. -/
def zeroExtend (W : Finset V) (x : W → K) : V → K :=
  ∑ w : W, x w • Pi.single w.val (1 : K)

omit [Fintype V] in
@[simp] theorem zeroExtend_apply_coe (W : Finset V) (x : W → K) (w : W) :
    zeroExtend W x w.val = x w := by
  rw [zeroExtend, Finset.sum_apply, Finset.sum_eq_single w]
  · simp
  · intro u _ hne
    have hv : w.val ≠ u.val := fun he => hne (Subtype.ext he.symm)
    simp [Pi.single_eq_of_ne hv]
  · simp

omit [Fintype V] in
@[simp] theorem zeroExtend_apply_of_notMem (W : Finset V) (x : W → K) {v : V}
    (hv : v ∉ W) : zeroExtend W x v = 0 := by
  rw [zeroExtend, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro w _
  have hne : v ≠ w.val := fun he => hv (he.symm ▸ w.property)
  simp [Pi.single_eq_of_ne hne]

theorem mulVec_zeroExtend {U : Type*} (M : Matrix U V K) (W : Finset V) (x : W → K) :
    M *ᵥ zeroExtend W x = M.submatrix id Subtype.val *ᵥ x := by
  change M.mulVecLin (zeroExtend W x) = _
  simp only [zeroExtend, map_sum, map_smul, mulVecLin_apply, Matrix.mulVec_single_one]
  funext v
  simp [mulVec, dotProduct, Finset.sum_apply, col_apply, mul_comm]

theorem sum_zeroExtend (W : Finset V) (x : W → K) :
    (∑ v, zeroExtend W x v) = ∑ w, x w := by
  simp only [zeroExtend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp [Pi.single_apply]

omit [DecidableEq P] in
/-- The rectangular kernel is exactly the eigenvalue-three equation for
the zero extension. -/
theorem mem_supportedEigenvectors_iff (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) :
    x ∈ supportedEigenvectors G roots ↔
      G.adjMatrix K *ᵥ zeroExtend (sharedExterior G roots) x =
        (3 : K) • zeroExtend (sharedExterior G roots) x := by
  change ((adjacencyShift G).submatrix id Subtype.val) *ᵥ x = 0 ↔ _
  rw [← mulVec_zeroExtend, adjacencyShift, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

private def frameVertex (roots : TriangleRoots P ↪ V) :
    TriangleRoots P ⊕ ↥(sharedExterior G roots) → V :=
  Sum.elim roots Subtype.val

omit [Fintype V] [Fintype P] in
private theorem shift_submatrix (f : P ↪ V) :
    (adjacencyShift G).submatrix f f = (3 : K) • 1 - (G.adjMatrix K).submatrix f f := by
  ext i j
  simp [adjacencyShift, Matrix.one_apply, f.injective.eq_iff]

omit [DecidableEq P] in
private theorem shift_on_exterior (roots : TriangleRoots P ↪ V) :
    (adjacencyShift G).submatrix
      (Subtype.val : ↥(sharedExterior G roots) → V) Subtype.val =
        exteriorMatrix G roots 0 := by
  rw [show (Subtype.val : ↥(sharedExterior G roots) → V) =
      (⟨Subtype.val, Subtype.val_injective⟩ : ↥(sharedExterior G roots) ↪ V) from rfl,
    shift_submatrix]
  have hZero : (of (fun _ _ => 0) :
      Matrix ↥(sharedExterior G roots) ↥(sharedExterior G roots) K) = 0 := rfl
  simp only [exteriorMatrix, hZero, add_zero]
  rfl

private theorem shifted_root_block_injective (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hk : (Fintype.card P : K) ≠ 3) :
    Function.Injective
      ((adjacencyShift G).submatrix roots roots).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro x hx
  rw [shift_submatrix G roots, sub_mulVec, smul_mulVec, one_mulVec] at hx
  have hCenterRow : (((G.adjMatrix K).submatrix roots roots) *ᵥ x) none =
      ∑ p : P × Bool, x (some p) := by
    simp [mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply, hCenter]
  have hLeafRow (p : P × Bool) :
      (((G.adjMatrix K).submatrix roots roots) *ᵥ x) (some p) =
        x none + x (some (partner p)) := by
    simp [mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply,
      (hCenter p).symm, leaves_adj_iff_partner G hG roots hCenter hPartner, ite_mul]
  have h0 : 3 * x none = ∑ p : P × Bool, x (some p) := by
    have h := congrFun hx none
    exact sub_eq_zero.mp (by simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hCenterRow] using h)
  have hLeaf (p : P × Bool) : 3 * x (some p) - x none - x (some (partner p)) = 0 := by
    have h := congrFun hx (some p)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hLeafRow,
      sub_sub] using h
  have hPair (p : P × Bool) : 2 * x (some p) = x none := by
    have hp := hLeaf p
    have hq := hLeaf (partner p)
    rw [partner_partner] at hq
    have hDiff : (4 : K) * (x (some p) - x (some (partner p))) = 0 := by
      linear_combination hp - hq
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (by decide))
    rw [← he] at hp
    linear_combination hp
  have hSum : 2 * (∑ p : P × Bool, x (some p)) = 2 * (Fintype.card P : K) * x none := by
    simp only [Finset.mul_sum, hPair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hZero : (2 : K) * (3 - (Fintype.card P : K)) * x none = 0 := by
    calc
      _ = 2 * (3 * x none) - 2 * (Fintype.card P : K) * x none := by ring
      _ = 0 := by rw [h0, hSum, sub_self]
  have hc := (mul_eq_zero.mp hZero).resolve_left
    (mul_ne_zero (by decide) (sub_ne_zero.mpr hk.symm))
  funext i
  cases i with
  | none => exact hc
  | some p =>
      have h := hPair p
      rw [hc] at h
      exact (mul_eq_zero.mp h).resolve_left (by decide)

omit [DecidableEq P] in
private theorem shift_on_frame (roots : TriangleRoots P ↪ V) :
    (adjacencyShift G).submatrix (frameVertex G roots) (frameVertex G roots) =
      fromBlocks ((adjacencyShift G).submatrix roots roots) 0 0
        (exteriorMatrix G roots 0) := by
  have hCross (i : TriangleRoots P) (w : ↥(sharedExterior G roots)) :
      adjacencyShift G (roots i) w.val = 0 := by
    obtain ⟨hne, hadj⟩ := (mem_sharedExterior G roots).mp w.property i
    simp [adjacencyShift, SimpleGraph.adjMatrix_apply, hne, hadj]
  ext i j
  cases i with
  | inl i =>
      cases j with
      | inl j => rfl
      | inr w => exact hCross i w
  | inr w =>
      cases j with
      | inl j =>
          change adjacencyShift G w.val (roots j) = 0
          rw [← adjacencyShift_transpose G]
          exact hCross j w
      | inr u => exact congrFun (congrFun (shift_on_exterior G roots) w) u

omit [DecidableEq P] in
private theorem frame_columns_mulVec_of_left_zero (roots : TriangleRoots P ↪ V)
    (x : TriangleRoots P ⊕ ↥(sharedExterior G roots) → K)
    (hx : x ∘ Sum.inl = 0) :
    ((adjacencyShift G).submatrix id (frameVertex G roots)) *ᵥ x =
      ((adjacencyShift G).submatrix id Subtype.val) *ᵥ (x ∘ Sum.inr) := by
  funext v
  simp [mulVec, dotProduct, Fintype.sum_sum_type, frameVertex,
    show ∀ i, x (Sum.inl i) = 0 from congrFun hx]

omit [DecidableEq P] in
private theorem finrank_ker_frame_columns
    (roots : TriangleRoots P ↪ V)
    (hRoot : Function.Injective ((adjacencyShift G).submatrix roots roots).mulVecLin) :
    finrank K (LinearMap.ker ((adjacencyShift G).submatrix id (frameVertex G roots)).mulVecLin) =
      finrank K (supportedEigenvectors G roots) := by
  let W := ↥(sharedExterior G roots)
  let L := LinearMap.ker ((adjacencyShift G).submatrix id (frameVertex G roots)).mulVecLin
  have hVanishing (x : L) : (x : TriangleRoots P ⊕ W → K) ∘ Sum.inl = 0 := by
    have hFull := LinearMap.mem_ker.mp x.property
    have hLocal : ((adjacencyShift G).submatrix (frameVertex G roots)
        (frameVertex G roots)) *ᵥ (x : TriangleRoots P ⊕ W → K) = 0 := by
      funext i
      exact congrFun hFull (frameVertex G roots i)
    rw [shift_on_frame, fromBlocks_mulVec] at hLocal
    apply hRoot
    funext i
    simpa using congrFun hLocal (Sum.inl i)
  let p := (LinearMap.funLeft K K (Sum.inr : W → TriangleRoots P ⊕ W)).comp L.subtype
  let e : L →ₗ[K] supportedEigenvectors G roots := p.codRestrict _ (by
    intro x
    apply LinearMap.mem_ker.mpr
    change ((adjacencyShift G).submatrix id Subtype.val) *ᵥ ((x : TriangleRoots P ⊕ W → K) ∘
      Sum.inr) = 0
    rw [← frame_columns_mulVec_of_left_zero G roots _ (hVanishing x)]
    exact LinearMap.mem_ker.mp x.property)
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      have hxy' : p x = p y := congrArg Subtype.val hxy
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact (congrFun (hVanishing x) i).trans (congrFun (hVanishing y) i).symm
      | inr i => exact congrFun hxy' i
    · intro x
      let y : TriangleRoots P ⊕ W → K := Sum.elim 0 x.val
      have hy : y ∈ L := by
        apply LinearMap.mem_ker.mpr
        change ((adjacencyShift G).submatrix id (frameVertex G roots)) *ᵥ y = 0
        rw [frame_columns_mulVec_of_left_zero G roots y rfl]
        exact LinearMap.mem_ker.mp x.property
      exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  exact (LinearEquiv.ofBijective e he).finrank_eq

/-- The nullity of the selected columns is the dimension of the global
eigenvectors supported on the common exterior. -/
theorem shared_exterior_lift_rank_bounds (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hk : (Fintype.card P : K) ≠ 3) :
    let d := finrank K (supportedEigenvectors G roots)
    let n := (sharedExterior G roots).card
    let r := (seidel G).rank
    let s := (exteriorMatrix G roots 0).rank
    n + (1 + 2 * Fintype.card P) ≤ d + r + 1 ∧
      2 * n + (1 + 2 * Fintype.card P) ≤ 2 * d + r + s + 1 := by
  dsimp only
  let f := frameVertex G roots
  let M := adjacencyShift G
  have hRoot := shifted_root_block_injective G hG roots hCenter hPartner hk
  have hSize : Fintype.card (TriangleRoots P) = 1 + 2 * Fintype.card P := by
    simp [Nat.add_comm, Nat.mul_comm]
  have hDiag : (M.submatrix f f).rank = (1 + 2 * Fintype.card P) +
      (exteriorMatrix G roots 0).rank := by
    rw [shift_on_frame G roots, rank_block_diagonal, Matrix.rank,
      LinearMap.finrank_range_of_inj hRoot, Module.finrank_pi, hSize]
  have hNull := LinearMap.finrank_range_add_finrank_ker (M.submatrix id f).mulVecLin
  rw [← Matrix.rank, finrank_ker_frame_columns G roots hRoot, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_coe, hSize] at hNull
  have hCols : (M.submatrix id f).rank ≤ M.rank := rank_submatrix_le _ _ _
  have hBoth := symmetric_principal_rank_bound M (adjacencyShift_transpose G) f
  rw [adjacencyShift_rank G hG] at hCols hBoth
  rw [hDiag] at hBoth
  omega

theorem two_triangles_lift_rank_bounds (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    let d := finrank K (supportedEigenvectors G roots)
    let r := (seidel G).rank
    let s := (exteriorMatrix G roots 0).rank
    44 ≤ d + r ∧ 84 ≤ 2 * d + r + s := by
  have hk : (Fintype.card (Fin 2) : K) ≠ 3 := by rw [Fintype.card_fin]; decide
  have h := shared_exterior_lift_rank_bounds G hG roots hCenter hPartner hk
  dsimp only at h ⊢
  rw [two_triangles_exterior_card G hG roots hCenter hPartner, Fintype.card_fin] at h
  omega

omit [DecidableEq P] in
/-- A global eigenvector supported on the exterior satisfies the local
eigenvector equations. -/
theorem supportedEigenvectors_le_local (roots : TriangleRoots P ↪ V) :
    supportedEigenvectors G roots ≤ LinearMap.ker (exteriorMatrix G roots 0).mulVecLin := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  rw [← shift_on_exterior G roots]
  funext w
  exact congrFun (LinearMap.mem_ker.mp hx) w.val

/-- Each independent direction of the local kernel that fails to lift costs
two dimensions of ambient rank. -/
theorem two_triangles_failed_lift_bound (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    let localNullity := finrank K (LinearMap.ker (exteriorMatrix G roots 0).mulVecLin)
    let d := finrank K (supportedEigenvectors G roots)
    2 * (localNullity - d) + (exteriorMatrix G roots 0).rank + 4 ≤ (seidel G).rank := by
  dsimp only
  have hLe := Submodule.finrank_mono (supportedEigenvectors_le_local G roots)
  have hNull := LinearMap.finrank_range_add_finrank_ker (exteriorMatrix G roots 0).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_coe,
    two_triangles_exterior_card G hG roots hCenter hPartner] at hNull
  have h := (two_triangles_lift_rank_bounds G hG roots hCenter hPartner).2
  omega

/-- At most one dimension of rank slack remains when s + 5 ≥ r.
In that case every local eigenvector extends by zero. -/
theorem two_triangles_all_lift_of_rank (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hNear : (seidel G).rank ≤ (exteriorMatrix G roots 0).rank + 5) :
    supportedEigenvectors G roots = LinearMap.ker (exteriorMatrix G roots 0).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le (supportedEigenvectors_le_local G roots)
  have h := two_triangles_failed_lift_bound G hG roots hCenter hPartner
  dsimp only at h
  omega

omit [DecidableEq P] in
/-- Every supported global eigenvector has sum zero on the common exterior. -/
theorem supportedEigenvectors_sum_eq_zero (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V) {x : ↥(sharedExterior G roots) → K}
    (hx : x ∈ supportedEigenvectors G roots) : (∑ w, x w) = 0 := by
  let y := zeroExtend (sharedExterior G roots) x
  have hShift : adjacencyShift G *ᵥ y = 0 := by
    dsimp only [y]
    rw [mulVec_zeroExtend]
    exact LinearMap.mem_ker.mp hx
  have hSum : (∑ v, (adjacencyShift G *ᵥ y) v) = (3 : K) * ∑ v, y v := by
    rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, adjacencyShift_transpose,
      show (1 : V → K) = Function.const V 1 from rfl, adjacencyShift_const G hG, mul_one]
    simp [dotProduct, Finset.mul_sum]
  rw [hShift] at hSum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hSum
  have hy := (mul_eq_zero.mp hSum.symm).resolve_left (by decide)
  rwa [show (∑ v, y v) = ∑ w, x w from sum_zeroExtend _ _] at hy

omit [DecidableEq P] in
private theorem corrected_apply_of_sum_zero (roots : TriangleRoots P ↪ V)
    (x : ↥(sharedExterior G roots) → K) (hSum : (∑ w, x w) = 0) :
    (exteriorMatrix G roots (-1)).mulVecLin x = (exteriorMatrix G roots 0).mulVecLin x := by
  have hEq : exteriorMatrix G roots (-1) =
      exteriorMatrix G roots 0 + of (fun _ _ => -1) := by
    have hZero : (of (fun _ _ => 0) :
        Matrix ↥(sharedExterior G roots) ↥(sharedExterior G roots) K) = 0 := rfl
    simp only [exteriorMatrix, hZero, add_zero]
  rw [mulVecLin_apply, hEq, add_mulVec, mulVecLin_apply]
  have hCorrection : (of (fun _ _ => -1) :
      Matrix ↥(sharedExterior G roots) ↥(sharedExterior G roots) K) *ᵥ x = 0 := by
    funext w
    simp only [mulVec, dotProduct, of_apply, neg_mul, one_mul, Finset.sum_neg_distrib,
      hSum, neg_zero, Pi.zero_apply]
  rw [hCorrection, add_zero]

omit [DecidableEq P] in
/-- The global lift also satisfies the corrected exterior block because the
rank-one correction vanishes on its coordinates. -/
theorem supportedEigenvectors_le_corrected (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V) :
    supportedEigenvectors G roots ≤ LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  rw [corrected_apply_of_sum_zero G roots x (supportedEigenvectors_sum_eq_zero G hG roots hx)]
  exact LinearMap.mem_ker.mp (supportedEigenvectors_le_local G roots hx)

/-- When the corrected Gram block attains its rank limit, precisely its
zero-sum kernel vectors extend by zero to global eigenvectors. -/
theorem two_triangles_corrected_lift_iff_of_rank (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hNear : (seidel G).rank ≤ (exteriorMatrix G roots (-1)).rank + 5)
    (x : ↥(sharedExterior G roots) → K) :
    x ∈ supportedEigenvectors G roots ↔
      (exteriorMatrix G roots (-1)) *ᵥ x = 0 ∧ (∑ w, x w) = 0 := by
  let W := ↥(sharedExterior G roots)
  let σ : (W → K) →ₗ[K] K := ∑ w : W, LinearMap.proj w
  let Q := LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin ⊓ LinearMap.ker σ
  have hQ (y : W → K) : y ∈ Q ↔
      (exteriorMatrix G roots (-1)) *ᵥ y = 0 ∧ (∑ w, y w) = 0 := by
    simp [Q, σ, LinearMap.mem_ker, LinearMap.sum_apply]
  have hLe : supportedEigenvectors G roots ≤ Q := by
    intro y hy
    exact (hQ y).mpr ⟨LinearMap.mem_ker.mp (supportedEigenvectors_le_corrected G hG roots hy),
      supportedEigenvectors_sum_eq_zero G hG roots hy⟩
  have hLocal : Q ≤ LinearMap.ker (exteriorMatrix G roots 0).mulVecLin := by
    intro y hy
    obtain ⟨hZero, hSum⟩ := (hQ y).mp hy
    apply LinearMap.mem_ker.mpr
    rw [← corrected_apply_of_sum_zero G roots y hSum]
    exact hZero
  have hCorr : Q ≤ LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin := inf_le_left
  have hEq : supportedEigenvectors G roots = Q := by
    apply Submodule.eq_of_le_of_finrank_le hLe
    have hLocalDim := Submodule.finrank_mono hLocal
    have hCorrDim := Submodule.finrank_mono hCorr
    have hLocalNull := LinearMap.finrank_range_add_finrank_ker (exteriorMatrix G roots 0).mulVecLin
    have hCorrNull := LinearMap.finrank_range_add_finrank_ker (exteriorMatrix G roots (-1)).mulVecLin
    rw [← Matrix.rank, Module.finrank_pi, Fintype.card_coe,
      two_triangles_exterior_card G hG roots hCenter hPartner] at hLocalNull hCorrNull
    have hBound := (two_triangles_lift_rank_bounds G hG roots hCenter hPartner).2
    omega
  rw [hEq, hQ]


end Graph

end

end FloodAsymmetryKernelLift
end

section

/-!
# The exterior adjacency operator modulo seven

The fan incidence intertwines the exterior shifted adjacency with an
invertible operator. As a result, its kernel already records the global
eigenvectors supported in the exterior.
The Schur complement has the same image as the shift on balanced vectors.
-/

namespace FloodAsymmetryExteriorOperator

open Finset Matrix Module
open FloodGraphFoundation FloodAsymmetryRootCount FloodAsymmetryRootFrame
open FloodAsymmetrySharedTriangles
  (K gram gram_entry gram_transpose seidel TriangleRoots sharedExterior mem_sharedExterior)
open FloodAsymmetryKernelLift
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

variable (G : SimpleGraph V) (z : V)

private abbrev A := G.adjMatrix K
private abbrev F := Fan G z
private abbrev O := Outer G z

/-- Fan-to-exterior incidence. A column records both labels of an exterior vertex. -/
def fanIncidence : Matrix (F G z) (O G z) K :=
  (A G).submatrix Subtype.val Subtype.val

private def fanAdjacency : Matrix (F G z) (F G z) K :=
  (A G).submatrix Subtype.val Subtype.val

private def exteriorAdjacency : Matrix (O G z) (O G z) K :=
  (A G).submatrix Subtype.val Subtype.val

/-- The shift by three of the adjacency on the second subconstituent. -/
def exteriorShift : Matrix (O G z) (O G z) K :=
  (3 : K) • 1 - exteriorAdjacency G z

/-- The matrix whose principal restrictions are the corrected two-triangle
windows. -/
def correctedExterior : Matrix (O G z) (O G z) K :=
  exteriorShift G z - of (fun _ _ => 1)

theorem correctedExterior_entry (u v : O G z) :
    correctedExterior G z u v =
      3 * (if u = v then 1 else 0) - (A G) u.val v.val - 1 := by
  simp [correctedExterior, exteriorShift, exteriorAdjacency, Matrix.one_apply, smul_eq_mul]

private def fanAffine (a b c : K) : Matrix (F G z) (F G z) K :=
  a • 1 + b • fanAdjacency G z + of (fun _ _ => c)

omit [DecidableEq V] in
private theorem card_fan (hG : G.IsSRGWith 99 14 1 2) : Fintype.card (F G z) = 14 := by
  rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hG.regular z]

private theorem card_outer (hG : G.IsSRGWith 99 14 1 2) : Fintype.card (O G z) = 84 := by
  rw [Fintype.card_coe, exterior_card G z hG]

private theorem sum_vertex_parts (f : V → K) :
    (∑ v, f v) = f z + (∑ i : F G z, f i.val) + (∑ y : O G z, f y.val) := by
  let s := insert z (G.neighborFinset z)
  have h := Finset.sum_sdiff (f := f) (Finset.subset_univ s)
  rw [Finset.sum_coe_sort (G.neighborFinset z), Finset.sum_coe_sort (exterior G z)]
  dsimp only [s] at h
  rw [← exterior] at h
  rw [Finset.sum_insert (G.notMem_neighborFinset_self z)] at h
  simpa only [add_comm] using h.symm

private theorem fanAdjacency_mulVec (hG : G.IsSRGWith 99 14 1 2) (x : F G z → K)
    (i : F G z) :
    (fanAdjacency G z *ᵥ x) i = x ((fanPairing G hG z).partner i) := by
  simp [fanAdjacency, mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
    fanPairing_adj G hG z, ite_mul]

private theorem fanAffine_mulVec (hG : G.IsSRGWith 99 14 1 2)
    (a b c : K) (x : F G z → K) (i : F G z) :
    (fanAffine G z a b c *ᵥ x) i =
      a * x i + b * x ((fanPairing G hG z).partner i) + c * ∑ j, x j := by
  rw [fanAffine, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fanAdjacency_mulVec G z hG]
  simp [mulVec, dotProduct, Finset.mul_sum]

/-- The matching part has just the two eigenvalues a+b and a-b. The
constant term vanishes on a kernel vector by the sum equation. -/
private theorem fanAffine_injective (hG : G.IsSRGWith 99 14 1 2)
    (a b c : K) (hab : a ^ 2 - b ^ 2 ≠ 0) :
    Function.Injective (fanAffine G z a b c).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro x hx
  let p := fanPairing G hG z
  let e : F G z ≃ F G z := ⟨p.partner, p.partner, p.involutive, p.involutive⟩
  have hSumMate : (∑ i, x (p.partner i)) = ∑ i, x i := Equiv.sum_comp e x
  have hSumConst (v : K) : (∑ _ : F G z, v) = 0 := by
    have hCard : (Fintype.card (F G z) : K) = 0 := by rw [card_fan G z hG]; decide
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard, zero_mul]
  have hRows (i : F G z) :
      a * x i + b * x (p.partner i) + c * ∑ j, x j = 0 := by
    simpa only [fanAffine_mulVec G z hG, Pi.zero_apply] using congrFun hx i
  have hSum : (a + b) * (∑ i, x i) = 0 := by
    have h := Finset.sum_eq_zero (s := (univ : Finset (F G z))) (fun i _ => hRows i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumMate, hSumConst, add_zero, add_mul]
      using h
  have hCoeff : a + b ≠ 0 := fun h => hab (by linear_combination (a - b) * h)
  have hxSum := (mul_eq_zero.mp hSum).resolve_left hCoeff
  funext i
  have hi := hRows i
  have hj := hRows (p.partner i)
  rw [hxSum, mul_zero, add_zero] at hi hj
  rw [p.involutive] at hj
  apply (mul_eq_zero.mp (show (a ^ 2 - b ^ 2) * x i = 0 by
    linear_combination a * hi - b * hj)).resolve_left hab

theorem fanIncidence_column_sum (hG : G.IsSRGWith 99 14 1 2) (y : O G z) :
    (∑ i : F G z, fanIncidence G z i y) = 2 := by
  have h := card_labelsAt G z hG y
  simp only [labelsAt, fanIncidence, submatrix_apply, SimpleGraph.adjMatrix_apply, G.adj_comm y.val]
    at h ⊢
  simp only [Finset.sum_boole, h, Nat.cast_ofNat]

private theorem fanExterior_nonadj (y : O G z) : ¬ G.Adj z y.val :=
  ((mem_exterior G).mp y.property).2

private theorem fan_ne_exterior (i : F G z) (y : O G z) : i.val ≠ y.val :=
  fun h => fanExterior_nonadj G z y (h ▸ fan_adj G i)

private theorem fanExterior_product_entry (hG : G.IsSRGWith 99 14 1 2)
    (i : F G z) (y : O G z) :
    (fanIncidence G z * exteriorAdjacency G z) i y =
      2 - fanIncidence G z i y - fanIncidence G z ((fanPairing G hG z).partner i) y := by
  have h := congrFun (congrFun (adjacency_equation G K hG) i.val) y.val
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    Matrix.one_apply_ne (fan_ne_exterior G z i y), mul_zero, zero_add, mul_one] at h
  rw [sum_vertex_parts G z] at h
  have hRoot : A G i.val z * A G z y.val = 0 := by
    simp [A, SimpleGraph.adjMatrix_apply, fanExterior_nonadj G z y]
  have hFan : (∑ j : F G z, A G i.val j.val * A G j.val y.val) =
      fanIncidence G z ((fanPairing G hG z).partner i) y := by
    conv_lhs =>
      arg 2
      intro j
      simp only [SimpleGraph.adjMatrix_apply, fanPairing_adj G hG z, ite_mul, one_mul, zero_mul]
    simp [fanIncidence]
  rw [hRoot, zero_add, hFan] at h
  change fanIncidence G z ((fanPairing G hG z).partner i) y +
      (fanIncidence G z * exteriorAdjacency G z) i y + fanIncidence G z i y = 2 at h
  linear_combination h

/-- Exterior adjacency intertwines with a fixed operator on the fan. -/
private theorem fanIncidence_mul_exteriorShift (hG : G.IsSRGWith 99 14 1 2) :
    fanIncidence G z * exteriorShift G z = fanAffine G z 4 1 (-1) * fanIncidence G z := by
  ext i y
  have h := fanAffine_mulVec G z hG 4 1 (-1) (fun j => fanIncidence G z j y) i
  change (fanAffine G z 4 1 (-1) * fanIncidence G z) i y = _ at h
  rw [exteriorShift, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.smul_apply, fanExterior_product_entry G z hG, h, fanIncidence_column_sum G z hG]
  simp only [smul_eq_mul, one_mul, neg_mul, sub_eq_add_neg]
  ring

/-- A local exterior eigenvector for three satisfies every fan equation. -/
theorem exteriorShift_kernel_le_incidence_kernel (hG : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker (exteriorShift G z).mulVecLin ≤ LinearMap.ker (fanIncidence G z).mulVecLin := by
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  change exteriorShift G z *ᵥ x = 0 at h
  have hProd : (fanAffine G z 4 1 (-1)) *ᵥ (fanIncidence G z *ᵥ x) = 0 := by
    rw [mulVec_mulVec, ← fanIncidence_mul_exteriorShift G z hG, ← mulVec_mulVec, h,
      mulVec_zero]
  apply LinearMap.mem_ker.mpr
  apply fanAffine_injective G z hG 4 1 (-1) (by decide)
  simpa using hProd

private theorem shift_submatrix_exterior :
    (adjacencyShift G).submatrix (Subtype.val : O G z → V) Subtype.val = exteriorShift G z := by
  ext u v
  simp [adjacencyShift, exteriorShift, exteriorAdjacency, Matrix.one_apply]

/-- When the fan equations hold, the shifted global operator is the zero
extension of the shifted exterior operator. -/
theorem adjacencyShift_zeroExtend_outer (x : O G z → K)
    (hx : fanIncidence G z *ᵥ x = 0) :
    adjacencyShift G *ᵥ zeroExtend (exterior G z) x =
      zeroExtend (exterior G z) (exteriorShift G z *ᵥ x) := by
  rw [mulVec_zeroExtend]
  funext v
  by_cases hv : v ∈ exterior G z
  · let y : O G z := ⟨v, hv⟩
    change ((adjacencyShift G).submatrix id Subtype.val *ᵥ x) y.val =
      zeroExtend (exterior G z) (exteriorShift G z *ᵥ x) y.val
    rw [zeroExtend_apply_coe]
    change ((adjacencyShift G).submatrix (Subtype.val : O G z → V) Subtype.val *ᵥ x) y =
      (exteriorShift G z *ᵥ x) y
    rw [shift_submatrix_exterior]
  · rw [zeroExtend_apply_of_notMem _ _ hv]
    by_cases hRoot : v = z
    · subst v
      have hDiag (y : O G z) : z ≠ y.val := ((mem_exterior G).mp y.property).1
      simp [mulVec, dotProduct, adjacencyShift, hDiag, fanExterior_nonadj G z,
        SimpleGraph.adjMatrix_apply]
    · have hFan : G.Adj z v := by
        by_contra h
        exact hv ((mem_exterior G).mpr ⟨Ne.symm hRoot, h⟩)
      let i : F G z := ⟨v, (SimpleGraph.mem_neighborFinset G z v).mpr hFan⟩
      change ((adjacencyShift G).submatrix id Subtype.val *ᵥ x) i.val = 0
      have hRow : ((adjacencyShift G).submatrix id Subtype.val *ᵥ x) i.val =
          -(fanIncidence G z *ᵥ x) i := by
        simp [mulVec, dotProduct, adjacencyShift, fan_ne_exterior G z i,
          fanIncidence, neg_mul, Finset.sum_neg_distrib]
      rw [hRow, hx, Pi.zero_apply, neg_zero]

/-- All exterior eigenvectors for three, and precisely those, extend by
zero to global eigenvectors over the field of order seven. -/
theorem exterior_eigenvector_iff_zeroExtend (hG : G.IsSRGWith 99 14 1 2) (x : O G z → K) :
    exteriorShift G z *ᵥ x = 0 ↔ adjacencyShift G *ᵥ zeroExtend (exterior G z) x = 0 := by
  constructor
  · intro hx
    have hInc := LinearMap.mem_ker.mp (exteriorShift_kernel_le_incidence_kernel G z hG
      (LinearMap.mem_ker.mpr hx))
    rw [adjacencyShift_zeroExtend_outer G z x hInc, hx]
    simp [zeroExtend]
  · intro hx
    rw [mulVec_zeroExtend] at hx
    funext y
    rw [← shift_submatrix_exterior]
    exact congrFun hx y.val

/-- Checking a vector on any common exterior requires only the second
subconstituent of the shared centre. -/
theorem shared_exterior_lift_iff_second_subconstituent
    {P : Type*} [Fintype P] (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots P ↪ V) (x : ↥(sharedExterior G roots) → K) :
    x ∈ supportedEigenvectors G roots ↔
      exteriorShift G (roots none) *ᵥ
        (fun y : O G (roots none) => zeroExtend (sharedExterior G roots) x y.val) = 0 := by
  let W := sharedExterior G roots
  let U := exterior G (roots none)
  let f : O G (roots none) → K := fun y => zeroExtend W x y.val
  have hWU : W ⊆ U := by
    intro v hv
    exact (mem_exterior G).mpr ((mem_sharedExterior G roots).mp hv none)
  have hExt : zeroExtend U f = zeroExtend W x := by
    funext v
    by_cases hv : v ∈ U
    · exact zeroExtend_apply_coe U f ⟨v, hv⟩
    · rw [zeroExtend_apply_of_notMem U f hv, zeroExtend_apply_of_notMem W x (fun hw => hv (hWU hw))]
  change (adjacencyShift G).submatrix id Subtype.val *ᵥ x = 0 ↔
    exteriorShift G (roots none) *ᵥ f = 0
  rw [exterior_eigenvector_iff_zeroExtend G (roots none) hG, hExt, mulVec_zeroExtend]

private def onesMatrix (I : Type*) : Matrix I I K := of (fun _ _ => 1)

private theorem adjacencyShift_sq (hG : G.IsSRGWith 99 14 1 2) :
    adjacencyShift G * adjacencyShift G = (2 : K) • onesMatrix V := by
  have hSq : A G * A G + A G = (12 : K) • 1 + (2 : K) • onesMatrix V :=
    adjacency_equation G K hG
  have h3 : (3 : K) • (1 : Matrix V V K) = 3 := by rw [Algebra.smul_def, mul_one, map_ofNat]
  have h12 : (12 : K) • (1 : Matrix V V K) = 12 := by rw [Algebra.smul_def, mul_one, map_ofNat]
  have h7 : (7 : Matrix V V K) = 0 := by
    rw [← map_ofNat (algebraMap K (Matrix V V K)) 7, show (7 : K) = 0 by decide, map_zero]
  have h21 : (21 : Matrix V V K) = 0 := by
    rw [← map_ofNat (algebraMap K (Matrix V V K)) 21, show (21 : K) = 0 by decide, map_zero]
  rw [adjacencyShift, h3]
  calc
    _ = 9 + (A G * A G + A G) - 7 * A G := by
      noncomm_ring
      norm_num [nsmul_eq_mul, zsmul_eq_mul]
      abel
    _ = (2 : K) • onesMatrix V := by
      rw [hSq, h12, h7, zero_mul, sub_zero, ← add_assoc,
        show (9 : Matrix V V K) + 12 = 21 by norm_num, h21, zero_add]

private theorem adjacencyShift_outer_apply (u v : O G z) :
    adjacencyShift G u.val v.val = exteriorShift G z u v :=
  congrFun (congrFun (shift_submatrix_exterior G z) u) v

private theorem adjacencyShift_outer_root (u : O G z) :
    adjacencyShift G u.val z = 0 := by
  have h := (mem_exterior G).mp u.property
  simp [adjacencyShift, h.1.symm, SimpleGraph.adjMatrix_apply,
    G.adj_comm u.val z, h.2]

private theorem adjacencyShift_fan_outer (a : F G z) (u : O G z) :
    adjacencyShift G a.val u.val = -fanIncidence G z a u := by
  simp [adjacencyShift, fan_ne_exterior G z a u, fanIncidence]

private theorem adjacencyShift_outer_fan (u : O G z) (a : F G z) :
    adjacencyShift G u.val a.val = -fanIncidence G z a u := by
  simp [adjacencyShift, (fan_ne_exterior G z a u).symm,
    fanIncidence, SimpleGraph.adjMatrix_apply, G.adj_comm u.val a.val]

private theorem exteriorShift_row_sum (hG : G.IsSRGWith 99 14 1 2) (u : O G z) :
    (∑ v, exteriorShift G z u v) = 5 := by
  have h : (∑ v : V, adjacencyShift G u.val v) = 3 := by
    simpa only [mulVec, dotProduct, Function.const_apply, mul_one] using
      congrFun (adjacencyShift_const G hG (1 : K)) u.val
  rw [sum_vertex_parts G z, adjacencyShift_outer_root G z u, zero_add] at h
  simp_rw [adjacencyShift_outer_fan G z u, adjacencyShift_outer_apply G z u] at h
  rw [Finset.sum_neg_distrib, fanIncidence_column_sum G z hG] at h
  linear_combination h

private theorem exteriorShift_mul_self (hG : G.IsSRGWith 99 14 1 2) :
    exteriorShift G z * exteriorShift G z =
      (2 : K) • onesMatrix (O G z) - (fanIncidence G z)ᵀ * fanIncidence G z := by
  ext u v
  have h : (∑ w : V, adjacencyShift G u.val w * adjacencyShift G w v.val) = 2 := by
    have hSq := congrFun (congrFun (adjacencyShift_sq G hG) u.val) v.val
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, onesMatrix, of_apply, mul_one] using hSq
  rw [sum_vertex_parts G z, adjacencyShift_outer_root G z u, zero_mul, zero_add] at h
  simp_rw [adjacencyShift_outer_fan G z u, adjacencyShift_fan_outer, neg_mul_neg,
    adjacencyShift_outer_apply] at h
  change ((fanIncidence G z)ᵀ * fanIncidence G z) u v +
    (exteriorShift G z * exteriorShift G z) u v = 2 at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, onesMatrix, of_apply, smul_eq_mul, mul_one]
  linear_combination h

private theorem exteriorShift_transpose : (exteriorShift G z)ᵀ = exteriorShift G z := by
  rw [exteriorShift, transpose_sub, transpose_smul, transpose_one, exteriorAdjacency,
    transpose_submatrix, G.transpose_adjMatrix]

theorem correctedExterior_transpose : (correctedExterior G z)ᵀ = correctedExterior G z := by
  rw [correctedExterior, transpose_sub, exteriorShift_transpose]
  rfl

/-- Common-neighbor counts determine the Gram matrix of the corrected
exterior columns through their two labels. -/
theorem correctedExterior_mul_self (hG : G.IsSRGWith 99 14 1 2) :
    correctedExterior G z * correctedExterior G z =
      -((fanIncidence G z)ᵀ * fanIncidence G z) - of (fun _ _ => 1) := by
  let L := exteriorShift G z
  let J := onesMatrix (O G z)
  let B := fanIncidence G z
  have hL : L * J = (5 : K) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, onesMatrix, of_apply, mul_one]
    exact exteriorShift_row_sum G z hG u
  have hR : J * L = (5 : K) • J := by
    have h := congrArg Matrix.transpose hL
    simpa only [transpose_mul, transpose_smul, show Jᵀ = J from rfl,
      show Lᵀ = L from exteriorShift_transpose G z] using h
  have hJJ : J * J = 0 := by
    ext u v
    simp only [Matrix.mul_apply, J, onesMatrix, of_apply, Finset.sum_const, Finset.card_univ,
      card_outer G z hG, nsmul_eq_mul, mul_one, Matrix.zero_apply]
    decide
  change (L - J) * (L - J) = -(Bᵀ * B) - J
  calc
    _ = L * L - L * J - J * L + J * J := by noncomm_ring
    _ = _ := by
      rw [show L * L = (2 : K) • J - Bᵀ * B from exteriorShift_mul_self G z hG, hL, hR, hJJ, add_zero]
      ext u v
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, J, onesMatrix,
        of_apply, mul_one]
      have hField : (2 : K) - 5 - 5 = -1 := by decide
      linear_combination hField

private theorem adjacencyShift_mul_gram (hG : G.IsSRGWith 99 14 1 2) :
    adjacencyShift G * gram G = 0 := by
  have hJ : adjacencyShift G * onesMatrix V = (3 : K) • onesMatrix V := by
    ext i j
    have h := congrFun (adjacencyShift_const G hG (1 : K)) i
    change (adjacencyShift G * onesMatrix V) i j = _
    exact h.trans (by simp [onesMatrix])
  change adjacencyShift G * (adjacencyShift G + (4 : K) • onesMatrix V) = 0
  rw [mul_add, mul_smul_comm, adjacencyShift_sq G hG, hJ, smul_smul, ← add_smul,
    show (2 : K) + 4 * 3 = 0 by decide, zero_smul]

/-- The rank bound following from the incidence of the Gram image with
the kernel of the shifted adjacency over the field of order seven. -/
theorem seidel_rank_le_49 (hG : G.IsSRGWith 99 14 1 2) :
    (seidel G).rank ≤ 49 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero (adjacencyShift_mul_gram G hG)
  rw [adjacencyShift_rank G hG, ← FloodAsymmetrySharedTriangles.seidel_rank_eq_gram_rank,
    hG.card] at h
  omega

/-- The fan principal block, determined by the seven partner pairs. -/
def fanGram : Matrix (F G z) (F G z) K :=
  (gram G).submatrix Subtype.val Subtype.val

/-- The Gram entries between the fan and the exterior, determined by the labels. -/
def fanContacts : Matrix (F G z) (O G z) K :=
  (gram G).submatrix Subtype.val Subtype.val

private theorem fanGram_eq_fanAffine : fanGram G z = fanAffine G z 3 (-1) 4 := by
  ext i j
  simp [fanGram, gram, fanAffine, fanAdjacency, Matrix.one_apply, sub_eq_add_neg]

private theorem fanGram_injective (hG : G.IsSRGWith 99 14 1 2) :
    Function.Injective (fanGram G z).mulVecLin := by
  rw [fanGram_eq_fanAffine]
  exact fanAffine_injective G z hG 3 (-1) 4 (by decide)

private abbrev globalKernel := LinearMap.ker (adjacencyShift G).mulVecLin

private def fanRestriction : globalKernel G →ₗ[K] (F G z → K) :=
  (LinearMap.funLeft K K Subtype.val).comp (globalKernel G).subtype

private theorem fanRestriction_surjective (hG : G.IsSRGWith 99 14 1 2) :
    Function.Surjective (fanRestriction G z) := by
  have hSurj := LinearMap.surjective_of_injective (fanGram_injective G z hG)
  intro f
  obtain ⟨x, hx⟩ := hSurj f
  let u := zeroExtend (G.neighborFinset z) x
  have hU : gram G *ᵥ u ∈ globalKernel G := by
    apply LinearMap.mem_ker.mpr
    change adjacencyShift G *ᵥ (gram G *ᵥ u) = 0
    rw [mulVec_mulVec, adjacencyShift_mul_gram G hG, zero_mulVec]
  refine ⟨⟨gram G *ᵥ u, hU⟩, ?_⟩
  funext i
  change (gram G *ᵥ zeroExtend (G.neighborFinset z) x) i.val = f i
  rw [mulVec_zeroExtend]
  exact congrFun hx i

private theorem root_zero_of_fan_zero (x : LinearMap.ker (fanRestriction G z)) :
    (x.val.val : V → K) z = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp x.val.property) z
  change (adjacencyShift G *ᵥ x.val.val) z = 0 at h
  rw [adjacencyShift, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, G.adjMatrix_mulVec_apply] at h
  have hFan (i : F G z) : x.val.val i.val = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) i
  rw [← Finset.sum_coe_sort (G.neighborFinset z)] at h
  simp only [hFan, Finset.sum_const_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

private theorem finrank_ker_fanRestriction (hG : G.IsSRGWith 99 14 1 2) :
    finrank K (LinearMap.ker (fanRestriction G z)) =
      finrank K (LinearMap.ker (exteriorShift G z).mulVecLin) := by
  let N := LinearMap.ker (fanRestriction G z)
  let S := LinearMap.ker (exteriorShift G z).mulVecLin
  let p := (LinearMap.funLeft K K (Subtype.val : O G z → V)).comp
    ((globalKernel G).subtype.comp N.subtype)
  have hExtend (x : N) : zeroExtend (exterior G z) (p x) = x.val.val := by
    funext v
    by_cases hv : v ∈ exterior G z
    · exact zeroExtend_apply_coe _ _ ⟨v, hv⟩
    · rw [zeroExtend_apply_of_notMem _ _ hv]
      by_cases hz : v = z
      · subst v
        exact (root_zero_of_fan_zero G z x).symm
      · have ha : G.Adj z v := by
          by_contra hn
          exact hv ((mem_exterior G).mpr ⟨Ne.symm hz, hn⟩)
        let i : F G z := ⟨v, (SimpleGraph.mem_neighborFinset G z v).mpr ha⟩
        exact (congrFun (LinearMap.mem_ker.mp x.property) i).symm
  let f : N →ₗ[K] S := p.codRestrict S (by
    intro x
    apply LinearMap.mem_ker.mpr
    apply (exterior_eigenvector_iff_zeroExtend G z hG (p x)).mpr
    rw [hExtend]
    exact LinearMap.mem_ker.mp x.val.property)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have hp : p x = p y := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      rw [← hExtend x, ← hExtend y, hp]
    · intro y
      let u : V → K := zeroExtend (exterior G z) y.val
      have hu : u ∈ globalKernel G :=
        (exterior_eigenvector_iff_zeroExtend G z hG y.val).mp (LinearMap.mem_ker.mp y.property)
      have hFan : (⟨u, hu⟩ : globalKernel G) ∈ N := by
        apply LinearMap.mem_ker.mpr
        funext i
        apply zeroExtend_apply_of_notMem
        intro hi
        exact ((mem_exterior G).mp hi).2 (fan_adj G i)
      refine ⟨⟨⟨u, hu⟩, hFan⟩, Subtype.ext ?_⟩
      funext v
      exact zeroExtend_apply_coe _ _ v
  exact (LinearEquiv.ofBijective f hf).finrank_eq

/-- Every second subconstituent has the same shifted rank as the Seidel
matrix of the full graph. -/
theorem exteriorShift_rank_eq_seidel (hG : G.IsSRGWith 99 14 1 2) :
    (exteriorShift G z).rank = (seidel G).rank := by
  have hGlobal := LinearMap.finrank_range_add_finrank_ker (adjacencyShift G).mulVecLin
  have hFan := LinearMap.finrank_range_add_finrank_ker (fanRestriction G z)
  have hLocal := LinearMap.finrank_range_add_finrank_ker (exteriorShift G z).mulVecLin
  rw [← Matrix.rank, adjacencyShift_rank G hG, Module.finrank_pi, hG.card] at hGlobal
  rw [LinearMap.range_eq_top.mpr (fanRestriction_surjective G z hG), finrank_top,
    Module.finrank_pi, card_fan G z hG, finrank_ker_fanRestriction G z hG] at hFan
  rw [← Matrix.rank, Module.finrank_pi, card_outer G z hG] at hLocal
  change 14 + finrank K (LinearMap.ker (exteriorShift G z).mulVecLin) =
    finrank K (LinearMap.ker (adjacencyShift G).mulVecLin) at hFan
  omega

private theorem fanIncidence_gram_entry (i j : F G z) :
    (fanIncidence G z * (fanIncidence G z)ᵀ) i j =
      ((fanFiber G z i.val ∩ fanFiber G z j.val).card : K) := by
  let p : O G z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let U : Finset (O G z) := univ.filter (fun y => G.Adj i.val y.val ∧ G.Adj j.val y.val)
  have hU : U.map p = fanFiber G z i.val ∩ fanFiber G z j.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hy).2
      have hOut := (mem_exterior G).mp y.property
      exact Finset.mem_inter.mpr ⟨(mem_fanFiber G).mpr ⟨hOut, hi⟩,
        (mem_fanFiber G).mpr ⟨hOut, hj⟩⟩
    · intro hv
      obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
      have hOut := (mem_fanFiber G).mp hi
      let y : O G z := ⟨v, (mem_exterior G).mpr hOut.1⟩
      exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, hOut.2, ((mem_fanFiber G).mp hj).2⟩, rfl⟩
  calc
    _ = ∑ y : O G z, if G.Adj i.val y.val ∧ G.Adj j.val y.val then 1 else 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hi : G.Adj i.val y.val <;> by_cases hj : G.Adj j.val y.val <;>
        simp [fanIncidence, SimpleGraph.adjMatrix_apply, hi, hj]
    _ = (U.card : K) := by rw [Finset.sum_boole]
    _ = _ := by rw [← Finset.card_map p, hU]

private theorem fanIncidence_gram (hG : G.IsSRGWith 99 14 1 2) :
    fanIncidence G z * (fanIncidence G z)ᵀ = fanAffine G z 4 (-1) 1 := by
  ext i j
  rw [fanIncidence_gram_entry]
  by_cases he : i = j
  · subst j
    rw [Finset.inter_self, fanFiber_card G z hG i]
    simp [fanAffine, fanAdjacency, SimpleGraph.adjMatrix_apply]
    decide
  · by_cases ha : G.Adj i.val j.val
    · have hEmpty : fanFiber G z i.val ∩ fanFiber G z j.val = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hw
        obtain ⟨⟨hz, _⟩, hi'⟩ := (mem_fanFiber G).mp hi
        have hj' := ((mem_fanFiber G).mp hj).2
        exact hz (adjacent_common_unique G hG ha
          (fan_adj G i).symm (fan_adj G j).symm hi' hj')
      rw [hEmpty]
      simp [fanAffine, fanAdjacency, SimpleGraph.adjMatrix_apply, he, ha]
    · have hNe : i.val ≠ j.val := fun h => he (Subtype.ext h)
      rw [FloodAsymmetrySharedTriangles.exterior_fibers_inter_card G hG
        (fan_adj G i) (fan_adj G j) hNe ha]
      simp [fanAffine, fanAdjacency, SimpleGraph.adjMatrix_apply, he, ha]

private theorem fanIncidence_row_sum (hG : G.IsSRGWith 99 14 1 2) (i : F G z) :
    (∑ y, fanIncidence G z i y) = 12 := by
  have h := fanIncidence_gram_entry G z i i
  rw [Finset.inter_self, fanFiber_card G z hG i, Nat.cast_ofNat] at h
  rw [← h, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hAdj : G.Adj i.val y.val <;> simp [fanIncidence, SimpleGraph.adjMatrix_apply, hAdj]

private theorem fanIncidence_mul_correctedExterior (hG : G.IsSRGWith 99 14 1 2) :
    fanIncidence G z * correctedExterior G z = fanAffine G z 4 1 0 * fanIncidence G z := by
  let B := fanIncidence G z
  ext i y
  have hConst : (B * (of (fun _ _ => 1) : Matrix (O G z) (O G z) K)) i y = 12 := by
    simp only [Matrix.mul_apply, of_apply, mul_one]
    exact fanIncidence_row_sum G z hG i
  have h₁ := fanAffine_mulVec G z hG 4 1 (-1) (fun j => B j y) i
  have h₂ := fanAffine_mulVec G z hG 4 1 0 (fun j => B j y) i
  change (fanAffine G z 4 1 (-1) * B) i y = _ at h₁
  change (fanAffine G z 4 1 0 * B) i y = _ at h₂
  rw [show (∑ j, B j y) = 2 from fanIncidence_column_sum G z hG y] at h₁ h₂
  rw [correctedExterior, Matrix.mul_sub, Matrix.sub_apply, fanIncidence_mul_exteriorShift G z hG,
    hConst, h₁, h₂]
  have hCancel : (-1 : K) * 2 - 12 = 0 := by decide
  linear_combination hCancel

theorem fanIncidence_correctedExterior_entry (hG : G.IsSRGWith 99 14 1 2)
    (a : F G z) (y : O G z) :
    (fanIncidence G z * correctedExterior G z) a y =
      4 * fanIncidence G z a y + fanIncidence G z ((fanPairing G hG z).partner a) y := by
  rw [fanIncidence_mul_correctedExterior G z hG]
  have h := fanAffine_mulVec G z hG 4 1 0 (fun b => fanIncidence G z b y) a
  change (fanAffine G z 4 1 0 * fanIncidence G z) a y = _ at h
  simpa only [one_mul, zero_mul, add_zero] using h

/-- Subtracting the constant matrix removes the constant term on the fan.
Each resulting label sum only depends on that label and its partner. -/
theorem fanIncidence_correctedExterior_apply (hG : G.IsSRGWith 99 14 1 2)
    (x : O G z → K) (a : F G z) :
    (fanIncidence G z *ᵥ (correctedExterior G z *ᵥ x)) a =
      4 * (fanIncidence G z *ᵥ x) a +
        (fanIncidence G z *ᵥ x) ((fanPairing G hG z).partner a) := by
  rw [mulVec_mulVec, fanIncidence_mul_correctedExterior G z hG, ← mulVec_mulVec,
    fanAffine_mulVec G z hG]
  ring

/-- The fourteen label-sum equations are independent. -/
theorem fanIncidence_surjective (hG : G.IsSRGWith 99 14 1 2) :
    Function.Surjective (fanIncidence G z).mulVecLin := by
  have hInj : Function.Injective (fanIncidence G z * (fanIncidence G z)ᵀ).mulVecLin := by
    rw [fanIncidence_gram G z hG]
    exact fanAffine_injective G z hG 4 (-1) 1 (by decide)
  have hSurj := LinearMap.surjective_of_injective hInj
  intro x
  obtain ⟨y, hy⟩ := hSurj x
  refine ⟨(fanIncidence G z)ᵀ *ᵥ y, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec]
  exact hy

/-- Exterior vectors whose sum on every label fibre is zero. -/
abbrev balancedExterior := LinearMap.ker (fanIncidence G z).mulVecLin

theorem balancedExterior_finrank (hG : G.IsSRGWith 99 14 1 2) :
    finrank K (balancedExterior G z) = 70 := by
  have h := LinearMap.finrank_range_add_finrank_ker (fanIncidence G z).mulVecLin
  rw [LinearMap.range_eq_top.mpr (fanIncidence_surjective G z hG), finrank_top,
    Module.finrank_pi, Module.finrank_pi, card_fan G z hG, card_outer G z hG] at h
  change 14 + finrank K (balancedExterior G z) = 84 at h
  omega

/-- The sum of the exterior coefficients is half the sum of their
label balances. -/
theorem sum_eq_zero_of_balanced (hG : G.IsSRGWith 99 14 1 2)
    (x : O G z → K) (hx : x ∈ balancedExterior G z) : (∑ y, x y) = 0 := by
  have h : (∑ i, (fanIncidence G z *ᵥ x) i) = 2 * ∑ y, x y := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, fanIncidence_column_sum G z hG]
    rw [Finset.mul_sum]
  rw [show fanIncidence G z *ᵥ x = 0 from LinearMap.mem_ker.mp hx] at h
  simp only [Pi.zero_apply, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by decide)

private theorem balanced_preserved (hG : G.IsSRGWith 99 14 1 2) (x : O G z → K)
    (hx : x ∈ balancedExterior G z) :
    (exteriorShift G z).mulVecLin x ∈ balancedExterior G z := by
  apply LinearMap.mem_ker.mpr
  change fanIncidence G z *ᵥ (exteriorShift G z *ᵥ x) = 0
  rw [mulVec_mulVec, fanIncidence_mul_exteriorShift G z hG, ← mulVec_mulVec,
    show fanIncidence G z *ᵥ x = 0 from LinearMap.mem_ker.mp hx, mulVec_zero]

/-- The exterior shift on the space satisfying all fan equations. -/
def balancedShift (hG : G.IsSRGWith 99 14 1 2) : Module.End K (balancedExterior G z) :=
  (exteriorShift G z).mulVecLin.restrict (balanced_preserved G z hG)

theorem balancedShift_mul_self (hG : G.IsSRGWith 99 14 1 2) :
    balancedShift G z hG * balancedShift G z hG = 0 := by
  apply LinearMap.ext
  intro x
  have hx : fanIncidence G z *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
  have hx' : fanIncidence G z *ᵥ (exteriorShift G z *ᵥ x.val) = 0 :=
    LinearMap.mem_ker.mp (balanced_preserved G z hG x.val x.property)
  have hSum : (∑ v, zeroExtend (exterior G z) x.val v) = 0 := by
    rw [sum_zeroExtend]
    exact sum_eq_zero_of_balanced G z hG x.val x.property
  have h : adjacencyShift G *ᵥ (adjacencyShift G *ᵥ zeroExtend (exterior G z) x.val) = 0 := by
    rw [mulVec_mulVec, adjacencyShift_sq G hG, smul_mulVec]
    funext v
    simp [onesMatrix, mulVec, dotProduct, hSum]
  rw [adjacencyShift_zeroExtend_outer G z x.val hx,
    adjacencyShift_zeroExtend_outer G z _ hx'] at h
  apply Subtype.ext
  funext y
  change (exteriorShift G z *ᵥ (exteriorShift G z *ᵥ x.val)) y = 0
  simpa only [zeroExtend_apply_coe, Pi.zero_apply] using congrFun h y.val

/-- On the seventy-dimensional space of balanced label weights, the
rank is exactly the ambient Seidel rank minus fourteen. -/
theorem balancedShift_rank_add (hG : G.IsSRGWith 99 14 1 2) :
    finrank K (LinearMap.range (balancedShift G z hG)) + 14 = (seidel G).rank := by
  have hLocal := LinearMap.finrank_range_add_finrank_ker (exteriorShift G z).mulVecLin
  rw [← Matrix.rank, exteriorShift_rank_eq_seidel G z hG,
    Module.finrank_pi, card_outer G z hG] at hLocal
  have hKernel : finrank K (LinearMap.ker (balancedShift G z hG)) =
      finrank K (LinearMap.ker (exteriorShift G z).mulVecLin) := by
    rw [balancedShift, LinearMap.ker_restrict]
    exact (Submodule.comapSubtypeEquivOfLe
      (exteriorShift_kernel_le_incidence_kernel G z hG)).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker (balancedShift G z hG)
  rw [hKernel, balancedExterior_finrank G z hG] at h
  omega

/-- The Schur complement of the fan in the Gram matrix on the fan and its exterior. -/
def exteriorSchur : Matrix (O G z) (O G z) K :=
  (gram G).submatrix Subtype.val Subtype.val -
    (fanContacts G z)ᵀ * ((fanGram G z)⁻¹ * fanContacts G z)

theorem fanIncidence_entry (a : F G z) (y : O G z) :
    fanIncidence G z a y = if a ∈ labelsAt G z y.val then 1 else 0 := by
  simp [fanIncidence, SimpleGraph.adjMatrix_apply, mem_labelsAt, G.adj_comm y.val]

theorem fanIncidence_dot_labels (w : O G z) (a b : F G z)
    (hab : a ≠ b) (hLabels : labelsAt G z w.val = {a, b}) (f : F G z → K) :
    (∑ i : F G z, fanIncidence G z i w * f i) = f a + f b := by
  simp_rw [fanIncidence_entry, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hFilter : (univ.filter fun i => i ∈ labelsAt G z w.val) = labelsAt G z w.val := by
    ext i
    simp
  rw [hFilter, hLabels, Finset.sum_pair hab]

private theorem fanContacts_entry (a : F G z) (y : O G z) :
    fanContacts G z a y = 4 - fanIncidence G z a y := by
  simp [fanContacts, fanIncidence, gram, fan_ne_exterior G z a y,
    sub_eq_add_neg, add_comm]

private def fanContactSolution (hG : G.IsSRGWith 99 14 1 2) : Matrix (F G z) (O G z) K :=
  of (fun a y => 4 - 3 * fanIncidence G z a y - fanIncidence G z ((fanPairing G hG z).partner a) y)

private theorem fanContactSolution_column_sum (hG : G.IsSRGWith 99 14 1 2) (y : O G z) :
    (∑ a : F G z, fanContactSolution G z hG a y) = -1 := by
  let p := fanPairing G hG z
  let e : F G z ≃ F G z := ⟨p.partner, p.partner, p.involutive, p.involutive⟩
  have hMate : (∑ a : F G z, fanIncidence G z ((fanPairing G hG z).partner a) y) =
      ∑ a : F G z, fanIncidence G z a y := Equiv.sum_comp e (fun a => fanIncidence G z a y)
  simp only [fanContactSolution, of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fan G z hG, hMate,
    fanIncidence_column_sum G z hG]
  decide

private theorem inv_mul_fanContacts (hG : G.IsSRGWith 99 14 1 2) :
    (fanGram G z)⁻¹ * fanContacts G z = fanContactSolution G z hG := by
  have hEq : fanGram G z * fanContactSolution G z hG = fanContacts G z := by
    ext a y
    have h := fanAffine_mulVec G z hG 3 (-1) 4 (fun i => fanContactSolution G z hG i y) a
    change (fanAffine G z 3 (-1) 4 * fanContactSolution G z hG) a y = _ at h
    rw [fanGram_eq_fanAffine, h, fanContactSolution_column_sum, fanContacts_entry]
    simp only [fanContactSolution, of_apply]
    rw [(fanPairing G hG z).involutive a]
    calc
      _ = 4 - (8 : K) * fanIncidence G z a y := by ring
      _ = _ := by rw [show (8 : K) = 1 by decide, one_mul]
  have hInv := Matrix.mulVec_injective_iff_isUnit.mp (fanGram_injective G z hG)
  rw [← hEq]
  exact Matrix.nonsing_inv_mul_cancel_left (A := fanGram G z) _
    ((Matrix.isUnit_iff_isUnit_det _).mp hInv)

/-- The correction to the entry in a row depends on its two labels and their partners. -/
theorem exteriorSchur_entry_of_labels (hG : G.IsSRGWith 99 14 1 2) (w y : O G z)
    (a b : F G z) (hab : a ≠ b) (hLabels : labelsAt G z w.val = {a, b}) :
    exteriorSchur G z w y = gram G w.val y.val - 2 -
      3 * (fanIncidence G z a y + fanIncidence G z b y) -
      (fanIncidence G z ((fanPairing G hG z).partner a) y +
        fanIncidence G z ((fanPairing G hG z).partner b) y) := by
  let X := fanContactSolution G z hG
  have hLabelSum := fanIncidence_dot_labels G z w a b hab hLabels (fun i => X i y)
  have hDot : ((fanContacts G z)ᵀ * X) w y =
      2 + 3 * (fanIncidence G z a y + fanIncidence G z b y) +
      (fanIncidence G z ((fanPairing G hG z).partner a) y +
        fanIncidence G z ((fanPairing G hG z).partner b) y) := by
    simp only [Matrix.mul_apply, transpose_apply]
    simp_rw [fanContacts_entry, sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show (∑ i, X i y) = -1 from
      fanContactSolution_column_sum G z hG y, hLabelSum]
    simp only [X, fanContactSolution, of_apply]
    calc
      _ = (-12 : K) + 3 * (fanIncidence G z a y + fanIncidence G z b y) +
          (fanIncidence G z ((fanPairing G hG z).partner a) y +
            fanIncidence G z ((fanPairing G hG z).partner b) y) := by ring
      _ = _ := by rw [show (-12 : K) = 2 by decide]
  rw [exteriorSchur, inv_mul_fanContacts G z hG]
  change gram G w.val y.val - ((fanContacts G z)ᵀ * X) w y = _
  rw [hDot]
  ring

private theorem exteriorSchur_eq_incidence_correction (hG : G.IsSRGWith 99 14 1 2) :
    exteriorSchur G z = exteriorShift G z + of (fun _ _ => 2) -
      (fanIncidence G z)ᵀ * (fanAffine G z 3 1 0 * fanIncidence G z) := by
  ext w y
  obtain ⟨a, b, hab, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG w)
  let B := fanIncidence G z
  let C := fanAffine G z 3 1 0 * B
  have hApply (i : F G z) : C i y = 3 * B i y + B ((fanPairing G hG z).partner i) y := by
    have h := fanAffine_mulVec G z hG 3 1 0 (fun j => B j y) i
    change C i y = _ at h
    simpa only [one_mul, zero_mul, add_zero] using h
  have hCorrection : (Bᵀ * C) w y = 3 * (B a y + B b y) +
      (B ((fanPairing G hG z).partner a) y + B ((fanPairing G hG z).partner b) y) := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    rw [fanIncidence_dot_labels G z w a b hab hLabels (fun i => C i y), hApply, hApply]
    ring
  have hGram : gram G w.val y.val = exteriorShift G z w y + 4 := by
    simp [gram, exteriorShift, exteriorAdjacency, Matrix.one_apply]
  rw [exteriorSchur_entry_of_labels G z hG w y a b hab hLabels, hGram,
    Matrix.sub_apply, Matrix.add_apply, of_apply]
  change exteriorShift G z w y + 4 - 2 - 3 * (B a y + B b y) -
      (B ((fanPairing G hG z).partner a) y + B ((fanPairing G hG z).partner b) y) =
    exteriorShift G z w y + 2 - (Bᵀ * C) w y
  rw [hCorrection]
  ring

/-- On vectors satisfying the fan equations, the Schur complement acts as
the shifted exterior adjacency. -/
theorem exteriorSchur_mulVec_of_balanced (hG : G.IsSRGWith 99 14 1 2)
    (x : O G z → K) (hx : x ∈ balancedExterior G z) :
    exteriorSchur G z *ᵥ x = exteriorShift G z *ᵥ x := by
  have hSum := sum_eq_zero_of_balanced G z hG x hx
  have hConst : (of (fun _ _ => 2) : Matrix (O G z) (O G z) K) *ᵥ x = 0 := by
    funext w
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, hSum, mul_zero]
  have hInc : fanIncidence G z *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  rw [exteriorSchur_eq_incidence_correction G z hG, sub_mulVec, add_mulVec, hConst,
    ← mulVec_mulVec, ← mulVec_mulVec, hInc, mulVec_zero, mulVec_zero, add_zero, sub_zero]

theorem correctedExterior_mulVec_of_balanced (hG : G.IsSRGWith 99 14 1 2)
    (x : O G z → K) (hx : x ∈ balancedExterior G z) :
    correctedExterior G z *ᵥ x = exteriorSchur G z *ᵥ x := by
  have hSum := sum_eq_zero_of_balanced G z hG x hx
  rw [exteriorSchur_mulVec_of_balanced G z hG x hx, correctedExterior, sub_mulVec]
  suffices hConst : (of (fun _ _ => 1) : Matrix (O G z) (O G z) K) *ᵥ x = 0 by rw [hConst, sub_zero]
  funext a
  simpa only [mulVec, dotProduct, of_apply, one_mul, Pi.zero_apply] using hSum

/-- The full corrected exterior equations impose balance, even though
a single principal window can have unbalanced kernel vectors. -/
theorem correctedExterior_mulVec_eq_zero_iff (hG : G.IsSRGWith 99 14 1 2)
    (x : O G z → K) :
    correctedExterior G z *ᵥ x = 0 ↔
      x ∈ balancedExterior G z ∧ exteriorSchur G z *ᵥ x = 0 := by
  constructor
  · intro hx
    have hZero : fanAffine G z 4 1 0 *ᵥ (fanIncidence G z *ᵥ x) = 0 := by
      rw [mulVec_mulVec, ← fanIncidence_mul_correctedExterior G z hG, ← mulVec_mulVec, hx, mulVec_zero]
    have hBal : x ∈ balancedExterior G z := by
      apply LinearMap.mem_ker.mpr
      apply fanAffine_injective G z hG 4 1 0 (by decide)
      simpa only [mulVecLin_apply, mulVec_zero] using hZero
    exact ⟨hBal, (correctedExterior_mulVec_of_balanced G z hG x hBal).symm.trans hx⟩
  · rintro ⟨hBal, hZero⟩
    rwa [correctedExterior_mulVec_of_balanced G z hG x hBal]

theorem exteriorSchur_apply_self (hG : G.IsSRGWith 99 14 1 2) (y : O G z) :
    exteriorSchur G z y y = -1 := by
  obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG y)
  have ha : a ∈ labelsAt G z y.val := by simp [hPair]
  have hb : b ∈ labelsAt G z y.val := by simp [hPair]
  have hPartner (i : F G z) (hi : i ∈ labelsAt G z y.val) :
      (fanPairing G hG z).partner i ∉ labelsAt G z y.val := by
    intro hMem
    exact (labelsAt_nonadj G z hG y hi hMem ((fanPairing G hG z).ne_self i).symm)
      ((fanPairing_adj G hG z i _).mpr rfl)
  rw [exteriorSchur_entry_of_labels G z hG y y a b hab hPair, gram_entry, if_pos rfl]
  simp only [fanIncidence_entry, if_pos ha, if_pos hb,
    if_neg (hPartner a ha), if_neg (hPartner b hb)]
  decide

theorem exteriorSchur_transpose : (exteriorSchur G z)ᵀ = exteriorSchur G z := by
  have hD : (fanGram G z)ᵀ = fanGram G z := by
    rw [fanGram, transpose_submatrix, gram_transpose]
  simp only [exteriorSchur, transpose_sub, transpose_submatrix, gram_transpose, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hD, Matrix.mul_assoc]

omit [DecidableEq V] in
private theorem exists_fan_label_outside (hG : G.IsSRGWith 99 14 1 2)
    (s : Finset (F G z)) (hs : s.card < 14) : ∃ a : F G z, a ∉ s := by
  have hCard : s.card < (univ : Finset (F G z)).card := by
    rwa [Finset.card_univ, card_fan G z hG]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  exact ⟨a, ha⟩

/-- Every two distinct exterior columns are linearly independent. -/
theorem exteriorSchur_independent_pair (hG : G.IsSRGWith 99 14 1 2) {u v : O G z} (huv : u ≠ v) :
    LinearIndepOn K (exteriorSchur G z).col ({u, v} : Set (O G z)) := by
  let H := exteriorSchur G z
  have hSelf (y : O G z) : H y y = -1 := exteriorSchur_apply_self G z hG y
  have hNonzero : H.col u ≠ 0 := by
    intro h
    have hu := congrFun h u
    change H u u = 0 at hu
    exact (by decide : (-1 : K) ≠ 0) ((hSelf u).symm.trans hu)
  rw [linearIndepOn_pair_iff H.col huv hNonzero]
  intro c hEq
  have hAt (w : O G z) : c * H w u = H w v := congrFun hEq w
  have hSymm : H v u = H u v := congrFun (congrFun (exteriorSchur_transpose G z) u) v
  have hAtV := hAt v
  rw [hSymm, ← hAt u, hSelf u, hSelf v] at hAtV
  have hSq : c ^ 2 = (1 : K) ^ 2 := by
    apply mul_right_cancel₀ (show (-1 : K) ≠ 0 by decide)
    simpa only [pow_two, one_mul, mul_assoc] using hAtV
  let p := fanPairing G hG z
  let L (y : O G z) := labelsAt G z y.val
  let active := L u ∪ L v
  let used := active ∪ active.image p.partner
  have hActive : active.card ≤ 4 := by
    have h := Finset.card_union_le (L u) (L v)
    rw [show (L u).card = 2 from card_labelsAt G z hG u,
      show (L v).card = 2 from card_labelsAt G z hG v] at h
    exact h
  have hUsed : used.card ≤ 8 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hActive (Finset.card_image_le.trans hActive))
  have hFresh (a : F G z) (ha : a ∉ used) :
      a ∉ L u ∧ p.partner a ∉ L u ∧ a ∉ L v ∧ p.partner a ∉ L v := by
    have haActive : a ∉ active := fun h => ha (Finset.mem_union_left _ h)
    have hpActive : p.partner a ∉ active := fun h => ha
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.partner a, h, p.involutive a⟩))
    exact ⟨fun h => haActive (Finset.mem_union_left _ h),
      fun h => hpActive (Finset.mem_union_left _ h),
      fun h => haActive (Finset.mem_union_right _ h),
      fun h => hpActive (Finset.mem_union_right _ h)⟩
  have hGram {a b : F G z} {w y : O G z} (hRow : L w = {a, b}) (hB : b ∉ L y) :
      gram G w.val y.val = 3 ∨ gram G w.val y.val = 4 := by
    have hNe : w.val ≠ y.val := by
      intro he
      apply hB
      rw [← (Subtype.ext he : w = y), hRow]
      simp
    rw [gram_entry, if_neg hNe]
    split_ifs <;> simp
  have hNeutral {a b : F G z} {w y : O G z}
      (hab : a ≠ b) (hRow : L w = {a, b})
      (hA : a ∉ L y) (hB : b ∉ L y)
      (hAP : (fanPairing G hG z).partner a ∉ L y) (hBP : (fanPairing G hG z).partner b ∉ L y) :
      H w y = 1 ∨ H w y = 2 := by
    change exteriorSchur G z w y = 1 ∨ exteriorSchur G z w y = 2
    rw [exteriorSchur_entry_of_labels G z hG w y a b hab hRow]
    simp only [L] at hA hB hAP hBP
    simp only [fanIncidence_entry, if_neg hA, if_neg hB, if_neg hAP, if_neg hBP]
    rcases hGram hRow hB with h | h <;> rw [h] <;> decide
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hc | hc
  · have hNotSubset : ¬ L u ⊆ L v := by
      intro hSub
      apply huv
      apply labelsAt_injective G z hG
      apply Finset.eq_of_subset_of_card_le hSub
      exact (card_labelsAt G z hG v).trans_le (card_labelsAt G z hG u).symm.le
    obtain ⟨a, hau, hav⟩ := Finset.not_subset.mp hNotSubset
    obtain ⟨b, hb⟩ := exists_fan_label_outside G z hG used (hUsed.trans_lt (by decide))
    obtain ⟨hbu, hbpu, hbv, hbpv⟩ := hFresh b hb
    change (fanPairing G hG z).partner b ∉ L u at hbpu
    change (fanPairing G hG z).partner b ∉ L v at hbpv
    have hab : a ≠ b := fun he => hbu (he ▸ hau)
    have hNot : ¬ G.Adj a.val b.val := by
      intro h
      have he := (fanPairing_adj G hG z a b).mp h
      apply hbpu
      rw [← he, (fanPairing G hG z).involutive a]
      exact hau
    obtain ⟨w, hRow⟩ := exists_outer_with_labels G z hG a b hab hNot
    change L w = {a, b} at hRow
    have hAPu : (fanPairing G hG z).partner a ∉ L u := by
      intro hMem
      exact (labelsAt_nonadj G z hG u hau hMem ((fanPairing G hG z).ne_self a).symm)
        ((fanPairing_adj G hG z a _).mpr rfl)
    have hU : H w u = 5 ∨ H w u = 6 := by
      change exteriorSchur G z w u = 5 ∨ exteriorSchur G z w u = 6
      rw [exteriorSchur_entry_of_labels G z hG w u a b hab hRow]
      simp only [L] at hau hbu hAPu hbpu
      simp only [fanIncidence_entry, if_pos hau, if_neg hbu, if_neg hAPu, if_neg hbpu]
      rcases hGram hRow hbu with h | h <;> rw [h] <;> decide
    have hV : H w v = 0 ∨ H w v = 1 ∨ H w v = 2 := by
      change exteriorSchur G z w v = 0 ∨ exteriorSchur G z w v = 1 ∨ exteriorSchur G z w v = 2
      rw [exteriorSchur_entry_of_labels G z hG w v a b hab hRow]
      simp only [L] at hav hbv hbpv
      simp only [fanIncidence_entry, if_neg hav, if_neg hbv, if_neg hbpv]
      by_cases ha : (fanPairing G hG z).partner a ∈ labelsAt G z v.val
      all_goals
        simp only [ha, if_true, if_false]
        rcases hGram hRow hbv with h | h <;> rw [h] <;> decide
    have he : H w u = H w v := by simpa only [hc, one_mul] using hAt w
    rcases hU with hu | hu <;> rcases hV with hv | hv | hv <;>
      rw [hu, hv] at he <;> revert he <;> decide
  · obtain ⟨a, ha⟩ := exists_fan_label_outside G z hG used (hUsed.trans_lt (by decide))
    let avoid := insert a (insert (p.partner a) used)
    have hAvoid : avoid.card < 14 := by
      have h₁ := Finset.card_insert_le (s := used) (a := p.partner a)
      have h₂ := Finset.card_insert_le (s := insert (p.partner a) used) (a := a)
      change (insert a (insert (p.partner a) used)).card < 14
      omega
    obtain ⟨b, hb⟩ := exists_fan_label_outside G z hG avoid hAvoid
    have hab : a ≠ b := fun he => hb (by simp [avoid, ← he])
    have hNot : ¬ G.Adj a.val b.val := fun h =>
      hb (by simp [avoid, ← (fanPairing_adj G hG z a b).mp h, p])
    have hUnused : b ∉ used := fun h => hb (by simp [avoid, h])
    obtain ⟨hau, hapu, hav, hapv⟩ := hFresh a ha
    obtain ⟨hbu, hbpu, hbv, hbpv⟩ := hFresh b hUnused
    obtain ⟨w, hRow⟩ := exists_outer_with_labels G z hG a b hab hNot
    change L w = {a, b} at hRow
    have he : (-1 : K) * H w u = H w v := by simpa only [hc] using hAt w
    rcases hNeutral hab hRow hau hbu hapu hbpu with hu | hu <;>
      rcases hNeutral hab hRow hav hbv hapv hbpv with hv | hv <;>
      rw [hu, hv] at he <;> revert he <;> decide

/-- Eliminating the fourteen neighbours leaves at most r - 14 free rank
in the exterior. All entries subtracted in the complement are fixed by the fan. -/
theorem exteriorSchur_rank_le (hG : G.IsSRGWith 99 14 1 2) :
    14 + (exteriorSchur G z).rank ≤ (seidel G).rank := by
  let D := fanGram G z
  let C := fanContacts G z
  let E : Matrix (O G z) (O G z) K := (gram G).submatrix Subtype.val Subtype.val
  let f : F G z ⊕ O G z → V := Sum.elim Subtype.val Subtype.val
  have hD : Dᵀ = D := by
    dsimp only [D, fanGram]
    rw [transpose_submatrix, gram_transpose]
  have hBlock : (gram G).submatrix f f = fromBlocks D C Cᵀ E := by
    ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · rw [← gram_transpose G]
      rfl
    · rfl
  have hInv : IsUnit D := Matrix.mulVec_injective_iff_isUnit.mp (fanGram_injective G z hG)
  have hX : D * (D⁻¹ * C) = C :=
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv)
  have h := FloodAsymmetrySharedTriangles.rank_eliminate_block D C (D⁻¹ * C) E hD hX
  change D.rank + (exteriorSchur G z).rank ≤ _ at h
  rw [Matrix.rank_of_isUnit D hInv, card_fan G z hG, ← hBlock] at h
  rw [FloodAsymmetrySharedTriangles.seidel_rank_eq_gram_rank]
  exact h.trans (Matrix.rank_submatrix_le _ _ _)

private theorem finrank_balancedShift_range_map (hG : G.IsSRGWith 99 14 1 2) :
    finrank K ((LinearMap.range (balancedShift G z hG)).map (balancedExterior G z).subtype) =
      finrank K (LinearMap.range (balancedShift G z hG)) :=
  (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm

/-- The Schur complement has exactly the image of the shifted adjacency
on balanced exterior vectors. -/
theorem exteriorSchur_range_eq_balancedShift_range (hG : G.IsSRGWith 99 14 1 2) :
    (exteriorSchur G z).mulVecLin.range =
      (LinearMap.range (balancedShift G z hG)).map (balancedExterior G z).subtype := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.val, exteriorSchur_mulVec_of_balanced G z hG _ x.property⟩
  · rw [finrank_balancedShift_range_map G z hG, ← Matrix.rank]
    have hUpper := exteriorSchur_rank_le G z hG
    have hBalanced := balancedShift_rank_add G z hG
    omega

theorem exteriorSchur_rank_add (hG : G.IsSRGWith 99 14 1 2) :
    (exteriorSchur G z).rank + 14 = (seidel G).rank := by
  rw [Matrix.rank, exteriorSchur_range_eq_balancedShift_range G z hG,
    finrank_balancedShift_range_map G z hG]
  exact balancedShift_rank_add G z hG

/-- Each column of the Schur complement satisfies the fan equations. -/
theorem fanIncidence_mul_exteriorSchur (hG : G.IsSRGWith 99 14 1 2) :
    fanIncidence G z * exteriorSchur G z = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hx : exteriorSchur G z *ᵥ x ∈ (exteriorSchur G z).mulVecLin.range := ⟨x, rfl⟩
  rw [exteriorSchur_range_eq_balancedShift_range G z hG] at hx
  obtain ⟨y, _, hy⟩ := hx
  rw [← mulVec_mulVec, zero_mulVec, ← hy]
  exact LinearMap.mem_ker.mp y.property

/-- The exterior Schur complement is a symmetric square-zero matrix. -/
theorem exteriorSchur_mul_self (hG : G.IsSRGWith 99 14 1 2) :
    exteriorSchur G z * exteriorSchur G z = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hx : exteriorSchur G z *ᵥ x ∈ (exteriorSchur G z).mulVecLin.range := ⟨x, rfl⟩
  rw [exteriorSchur_range_eq_balancedShift_range G z hG] at hx
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
  rw [← mulVec_mulVec, zero_mulVec, ← hy]
  change exteriorSchur G z *ᵥ ((balancedShift G z hG) y).val = 0
  rw [exteriorSchur_mulVec_of_balanced G z hG _ ((balancedShift G z hG) y).property]
  exact congrArg Subtype.val (LinearMap.congr_fun (balancedShift_mul_self G z hG) y)

/-- The Schur columns extend by zero to global eigenvectors for three. -/
theorem exteriorShift_mul_exteriorSchur (hG : G.IsSRGWith 99 14 1 2) :
    exteriorShift G z * exteriorSchur G z = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hBalanced : exteriorSchur G z *ᵥ x ∈ balancedExterior G z := by
    apply LinearMap.mem_ker.mpr
    change fanIncidence G z *ᵥ (exteriorSchur G z *ᵥ x) = 0
    rw [mulVec_mulVec, fanIncidence_mul_exteriorSchur G z hG, zero_mulVec]
  rw [← mulVec_mulVec, ← exteriorSchur_mulVec_of_balanced G z hG _ hBalanced, mulVec_mulVec,
    exteriorSchur_mul_self G z hG, zero_mulVec]

/-- The columns coming from the span of label indicators are killed by the Schur complement. -/
theorem exteriorSchur_mul_fanIncidence_transpose (hG : G.IsSRGWith 99 14 1 2) :
    exteriorSchur G z * (fanIncidence G z)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (fanIncidence_mul_exteriorSchur G z hG)
  rwa [transpose_mul, exteriorSchur_transpose, transpose_zero] at h

theorem exteriorSchur_column_rank_bound (hG : G.IsSRGWith 99 14 1 2)
    {I R : Type*} [Fintype I] [Fintype R] (f : I → O G z) (g : R → O G z) :
    14 + 2 * ((exteriorSchur G z).submatrix g f).rank ≤
      (seidel G).rank + ((exteriorSchur G z).submatrix f f).rank := by
  let H := exteriorSchur G z
  have h := symmetric_principal_rank_bound H (exteriorSchur_transpose G z) f
  have hSub : (H.submatrix g f).rank ≤ (H.submatrix id f).rank := by
    have hRows := Matrix.rank_submatrix_le (H.submatrix id f) g (id : I → I)
    simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using hRows
  have hr := exteriorSchur_rank_add G z hG
  change H.rank + 14 = (seidel G).rank at hr
  change 14 + 2 * (H.submatrix g f).rank ≤ (seidel G).rank + (H.submatrix f f).rank
  omega

/-- When the principal rank is at most one below the full Schur rank,
its kernel also vanishes in every exterior row. -/
theorem exteriorSchur_principal_kernel_eq_columns (hG : G.IsSRGWith 99 14 1 2)
    {I : Type*} [Fintype I] (f : I → O G z)
    (hRank : (seidel G).rank ≤ 15 + ((exteriorSchur G z).submatrix f f).rank) :
    LinearMap.ker ((exteriorSchur G z).submatrix f f).mulVecLin =
      LinearMap.ker ((exteriorSchur G z).submatrix id f).mulVecLin := by
  let D := (exteriorSchur G z).submatrix f f
  let R := (exteriorSchur G z).submatrix id f
  have hSub : LinearMap.ker R.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    exact congrFun (LinearMap.mem_ker.mp hx) (f i)
  have h := exteriorSchur_column_rank_bound G z hG f (id : O G z → O G z)
  change 14 + 2 * R.rank ≤ (seidel G).rank + D.rank at h
  change (seidel G).rank ≤ 15 + D.rank at hRank
  have hD := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hR := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  change D.rank + finrank K (LinearMap.ker D.mulVecLin) = _ at hD
  change R.rank + finrank K (LinearMap.ker R.mulVecLin) = _ at hR
  exact (Submodule.eq_of_le_of_finrank_le hSub (by omega)).symm

theorem exteriorSchur_column_nullity_add_rank_ge (hG : G.IsSRGWith 99 14 1 2)
    {I : Type*} [Fintype I] (f : I → O G z) :
    14 + Fintype.card I ≤
      finrank K (LinearMap.ker ((exteriorSchur G z).submatrix id f).mulVecLin) + (seidel G).rank := by
  have hNull := LinearMap.finrank_range_add_finrank_ker
    ((exteriorSchur G z).submatrix id f).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi] at hNull
  have hSub := rank_submatrix_le (exteriorSchur G z) id f
  have hRank := exteriorSchur_rank_add G z hG
  omega

end

end FloodAsymmetryExteriorOperator
end
