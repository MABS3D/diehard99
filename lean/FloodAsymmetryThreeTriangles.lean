/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import FloodAsymmetryExteriorOperator
import FloodAsymmetryFiberCover
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.Finite.Basic
import FloodAsymmetryCoordinates

section

/-!
# Comparing the common exteriors of three triangles

The corrected kernels of different pairs satisfy coupled equations on
their overlap. Independent failures cost two units of ambient rank.
Eliminating the entire fan gives one common Schur matrix whose columns
on the overlap are constrained by the three exteriors and the opposite cut.
-/

namespace FloodAsymmetryThreeTriangles

open Matrix Module FloodGraphFoundation
  FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift
  FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryExteriorOperator
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

private def padExterior (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V) :
    (S → K) →ₗ[K] (↥(sharedExterior G roots) → K) where
  toFun x w := zeroExtend S x w.val
  map_add' x y := by
    funext w
    by_cases hw : w.val ∈ S
    · have h (f : S → K) : zeroExtend S f w.val = f ⟨w.val, hw⟩ :=
        zeroExtend_apply_coe S f ⟨w.val, hw⟩
      simp [h]
    · simp [zeroExtend_apply_of_notMem S _ hw]
  map_smul' c x := by
    funext w
    by_cases hw : w.val ∈ S
    · have h (f : S → K) : zeroExtend S f w.val = f ⟨w.val, hw⟩ :=
        zeroExtend_apply_coe S f ⟨w.val, hw⟩
      simp [h]
    · simp [zeroExtend_apply_of_notMem S _ hw]

private theorem zeroExtend_padExterior (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V)
    (hS : S ⊆ sharedExterior G roots) (x : S → K) :
    zeroExtend (sharedExterior G roots) (padExterior G roots S x) = zeroExtend S x := by
  funext v
  by_cases hv : v ∈ sharedExterior G roots
  · exact zeroExtend_apply_coe _ _ ⟨v, hv⟩
  · rw [zeroExtend_apply_of_notMem _ _ hv, zeroExtend_apply_of_notMem _ _ (fun he => hv (hS he))]

private theorem sum_padExterior (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V)
    (hS : S ⊆ sharedExterior G roots) (x : S → K) :
    (∑ w, padExterior G roots S x w) = ∑ s, x s := by
  rw [← sum_zeroExtend (sharedExterior G roots), zeroExtend_padExterior G roots S hS,
    sum_zeroExtend]

private theorem corrected_mulVec_zero_of_gram (roots : TriangleRoots (Fin 2) ↪ V)
    (x : ↥(sharedExterior G roots) → K) (hSum : (∑ w, x w) = 0)
    (hGram : gram G *ᵥ zeroExtend (sharedExterior G roots) x = 0) :
    exteriorMatrix G roots (-1) *ᵥ x = 0 := by
  let W := ↥(sharedExterior G roots)
  let J : Matrix W W K := of (fun _ _ => 5)
  have hEq : (gram G).submatrix (Subtype.val : W → V) Subtype.val =
      exteriorMatrix G roots (-1) + J := by
    ext a b
    simp [FloodAsymmetrySharedTriangles.gram, exteriorMatrix, J, Matrix.one_apply]
    ring
  have hStrip : (gram G).submatrix (Subtype.val : W → V) Subtype.val *ᵥ x = 0 := by
    funext w
    rw [mulVec_zeroExtend] at hGram
    exact congrFun hGram w.val
  have hConst : J *ᵥ x = 0 := by
    funext w
    simp only [J, mulVec, dotProduct, of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, hSum, mul_zero]
  rwa [hEq, add_mulVec, hConst, add_zero] at hStrip

/-- The corrected local kernel restricted to vectors supported on S. -/
def overlapKernel (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V) :
    Submodule K (S → K) :=
  LinearMap.ker ((exteriorMatrix G roots (-1)).mulVecLin.comp (padExterior G roots S))

/-- The global Gram equations and the sum-zero equation on the same support. -/
def globalOverlapKernel (S : Finset V) : Submodule K (S → K) :=
  LinearMap.ker ((gram G).submatrix id (Subtype.val : S → V)).mulVecLin ⊓
    LinearMap.ker (∑ s : S, LinearMap.proj s)

/-- The known label incidence of the overlap, with rows indexed by all neighbours of z. -/
def overlapFanIncidence (z : V) (S : Finset V) : Matrix (Fan G z) S K :=
  (G.adjMatrix K).submatrix Subtype.val Subtype.val

/-- The three local equations, fan incidence, and sum-zero on the same support. -/
def commonOverlapKernel (roots other₁ other₂ : TriangleRoots (Fin 2) ↪ V) (S : Finset V) :
    Submodule K (S → K) :=
  overlapKernel G roots S ⊓ overlapKernel G other₁ S ⊓ overlapKernel G other₂ S ⊓
    LinearMap.ker (overlapFanIncidence G (roots none) S).mulVecLin ⊓
    LinearMap.ker (∑ s : S, LinearMap.proj s)

private theorem globalOverlapKernel_le_overlapKernel (roots : TriangleRoots (Fin 2) ↪ V)
    (S : Finset V) (hS : S ⊆ sharedExterior G roots) :
    globalOverlapKernel G S ≤ overlapKernel G roots S := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply corrected_mulVec_zero_of_gram G roots
  · rw [sum_padExterior G roots S hS]
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using LinearMap.mem_ker.mp hx.2
  · rw [zeroExtend_padExterior G roots S hS, mulVec_zeroExtend]
    exact LinearMap.mem_ker.mp hx.1

private theorem globalOverlapKernel_balanced (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V)
    (hS : S ⊆ sharedExterior G roots) {x : S → K} (hx : x ∈ globalOverlapKernel G S) :
    x ∈ LinearMap.ker (overlapFanIncidence G (roots none) S).mulVecLin := by
  have hSum : (∑ s : S, x s) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using LinearMap.mem_ker.mp hx.2
  apply LinearMap.mem_ker.mpr
  funext a
  have hEntry (s : S) : gram G a.val s.val = 4 - G.adjMatrix K a.val s.val := by
    have hAway := (mem_sharedExterior G roots).mp (hS s.property) none
    have hne : a.val ≠ s.val := fun he => hAway.2 (he ▸ fan_adj G a)
    simp [FloodAsymmetrySharedTriangles.gram, hne, sub_eq_add_neg, add_comm]
  have hGram : ((gram G).submatrix id (Subtype.val : S → V)) *ᵥ x = 0 :=
    LinearMap.mem_ker.mp hx.1
  have hRow : (∑ s : S, gram G a.val s.val * x s) = 0 := congrFun hGram a.val
  simp_rw [hEntry, sub_mul] at hRow
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSum, mul_zero, zero_sub, neg_eq_zero] at hRow
  exact hRow

theorem globalOverlapKernel_le_commonOverlapKernel
    (roots other₁ other₂ : TriangleRoots (Fin 2) ↪ V) (S : Finset V)
    (hS : S ⊆ sharedExterior G roots)
    (hS₁ : S ⊆ sharedExterior G other₁)
    (hS₂ : S ⊆ sharedExterior G other₂) :
    globalOverlapKernel G S ≤ commonOverlapKernel G roots other₁ other₂ S := by
  intro x hx
  exact ⟨⟨⟨⟨globalOverlapKernel_le_overlapKernel G roots S hS hx,
    globalOverlapKernel_le_overlapKernel G other₁ S hS₁ hx⟩,
    globalOverlapKernel_le_overlapKernel G other₂ S hS₂ hx⟩,
    globalOverlapKernel_balanced G roots S hS hx⟩, hx.2⟩

/-- Evaluate the global rows after compensating the contact of an exterior vector
with the selected triangle vertices. -/
def compensatedGramEquations (roots : TriangleRoots (Fin 2) ↪ V) :
    (↥(sharedExterior G roots) → K) →ₗ[K] (V → K) :=
  ((gram G).submatrix id (triangleExteriorFrame G roots)).mulVecLin.comp (compensatedExterior G roots)

/-- Every independent failure of a full corrected window kernel
to lift to the compensated global equations costs two units of rank. -/
theorem seidel_rank_ge_from_full_window_kernel (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p)))) :
    let H := exteriorMatrix G roots (-1)
    H.rank + 5 + 2 * finrank K (LinearMap.range
      ((compensatedGramEquations G roots).domRestrict (LinearMap.ker H.mulVecLin))) ≤ (seidel G).rank := by
  dsimp only
  let f := triangleExteriorFrame G roots
  let A := (gram G).submatrix f f
  let B := (gram G).submatrix id f
  let K₀ := LinearMap.ker A.mulVecLin
  let L := B.mulVecLin.domRestrict K₀
  let H := exteriorMatrix G roots (-1)
  let Q := LinearMap.ker H.mulVecLin
  have hLocal (x : Q) : compensatedExterior G roots x.val ∈ K₀ := by
    apply LinearMap.mem_ker.mpr
    change A *ᵥ compensatedExterior G roots x.val = 0
    have hx : exteriorMatrix G roots (-1) *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    rw [two_triangles_frame_mulVec_compensatedExterior G hG roots hCenter hPartner, hx]
    funext i
    cases i <;> rfl
  have hRange : finrank K (LinearMap.range ((compensatedGramEquations G roots).domRestrict Q)) ≤
      finrank K (LinearMap.range L) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨compensatedExterior G roots x.val, hLocal x⟩, rfl⟩
  have hBudget := symmetric_principal_rank_with_kernel_failures (gram G) (gram_transpose G) f
  change A.rank + 2 * finrank K (LinearMap.range L) ≤ (gram G).rank at hBudget
  have hFrame := two_triangles_rank_le_frame G hG roots hCenter hPartner
  change 5 + H.rank ≤ A.rank at hFrame
  rw [← seidel_rank_eq_gram_rank] at hBudget
  change H.rank + 5 + 2 * finrank K (LinearMap.range ((compensatedGramEquations G roots).domRestrict Q)) ≤
    (seidel G).rank
  omega

/-- With at most one unit of rank slack every corrected kernel vector
of a full exterior window satisfies the compensated global equations. -/
theorem full_window_kernel_le_compensatedGramKernel_of_rank (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (hRank : (seidel G).rank ≤ 6 + (exteriorMatrix G roots (-1)).rank) :
    LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin ≤ LinearMap.ker (compensatedGramEquations G roots) := by
  let Q := LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin
  let L := (compensatedGramEquations G roots).domRestrict Q
  have h := seidel_rank_ge_from_full_window_kernel G hG roots hCenter hPartner
  change _ + 5 + 2 * finrank K (LinearMap.range L) ≤ (seidel G).rank at h
  have hZero : finrank K (LinearMap.range L) = 0 := by omega
  have hMap := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hZero)
  intro x hx
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hMap (⟨x, hx⟩ : Q))

/-- The excess dimension of one overlap kernel over the global kernel
is charged twice against the ambient rank. The extra leaf detects
the sum of coordinates on the overlap. -/
theorem seidel_rank_ge_from_global_overlap_kernel (hG : G.IsSRGWith 99 14 1 2)
    (roots : TriangleRoots (Fin 2) ↪ V) (S : Finset V) (hS : S ⊆ sharedExterior G roots)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (v : V) (hv : G.Adj v (roots none))
    (hvLeaf : ∀ p, v ≠ roots (some p) ∧ ¬G.Adj v (roots (some p)))
    (hvS : ∀ s ∈ S, v ≠ s ∧ ¬G.Adj v s) :
    5 + (exteriorMatrix G roots (-1)).rank +
      2 * (finrank K (overlapKernel G roots S) -
        finrank K (globalOverlapKernel G S)) ≤ (seidel G).rank := by
  let U := overlapKernel G roots S
  let Q := LinearMap.ker (exteriorMatrix G roots (-1)).mulVecLin
  let L := (compensatedGramEquations G roots).domRestrict Q
  let q : U →ₗ[K] Q := ((padExterior G roots S).domRestrict U).codRestrict Q fun x => x.property
  let R := L.comp q
  have hLift (x : LinearMap.ker R) : x.val.val ∈ globalOverlapKernel G S := by
    let y := padExterior G roots S x.val.val
    have hGlobal : ((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ
        compensatedExterior G roots y = 0 := LinearMap.mem_ker.mp x.property
    have hDetect := two_triangles_compensatedExterior_at_another_leaf G roots y v hv hvLeaf
      (fun w hw => hvS w.val (by
        by_contra hNot
        exact hw (zeroExtend_apply_of_notMem S x.val.val hNot)))
    have hSum : (∑ w, y w) = 0 := by
      rw [show _ = (0 : K) from congrFun hGlobal v] at hDetect
      exact (mul_eq_zero.mp hDetect.symm).resolve_left (by decide)
    have hxSum : (∑ s : S, x.val.val s) = 0 := by
      rw [← sum_padExterior G roots S hS]
      exact hSum
    have hxGram : gram G *ᵥ zeroExtend S x.val.val = 0 := by
      rw [gram_columns_compensatedExterior_of_sum_zero G roots y hSum, ← mulVec_zeroExtend,
        zeroExtend_padExterior G roots S hS] at hGlobal
      exact hGlobal
    rw [mulVec_zeroExtend] at hxGram
    exact ⟨LinearMap.mem_ker.mpr hxGram,
      LinearMap.mem_ker.mpr (by simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using hxSum)⟩
  let incl := U.subtype.comp (LinearMap.ker R).subtype
  have hIncl : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  have hKer : finrank K (LinearMap.ker R) ≤ finrank K (globalOverlapKernel G S) := by
    rw [← LinearMap.finrank_range_of_inj hIncl]
    exact Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact hLift x)
  have hRange : finrank K (LinearMap.range R) ≤ finrank K (LinearMap.range L) :=
    Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact ⟨q x, rfl⟩)
  have hDim := LinearMap.finrank_range_add_finrank_ker R
  have hBudget := seidel_rank_ge_from_full_window_kernel G hG roots hCenter hPartner
  change _ + 5 + 2 * finrank K (LinearMap.range L) ≤ (seidel G).rank at hBudget
  change 5 + (exteriorMatrix G roots (-1)).rank + 2 *
    (finrank K U - finrank K (globalOverlapKernel G S)) ≤ (seidel G).rank
  omega

/-- The three windows give a computable lower bound from their kernel dimensions
on the overlap, together with the fan equations. -/
theorem seidel_rank_ge_from_overlap_kernels (hG : G.IsSRGWith 99 14 1 2)
    (roots other₁ other₂ : TriangleRoots (Fin 2) ↪ V) (S : Finset V)
    (hS : S ⊆ sharedExterior G roots)
    (hS₁ : S ⊆ sharedExterior G other₁)
    (hS₂ : S ⊆ sharedExterior G other₂)
    (hCenter : ∀ p, G.Adj (roots none) (roots (some p)))
    (hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))))
    (v : V) (hv : G.Adj v (roots none))
    (hvLeaf : ∀ p, v ≠ roots (some p) ∧ ¬G.Adj v (roots (some p)))
    (hvS : ∀ s ∈ S, v ≠ s ∧ ¬G.Adj v s) :
    5 + (exteriorMatrix G roots (-1)).rank +
      2 * (finrank K (overlapKernel G roots S) -
        finrank K (commonOverlapKernel G roots other₁ other₂ S)) ≤ (seidel G).rank := by
  have hLe := Submodule.finrank_mono (globalOverlapKernel_le_commonOverlapKernel G roots other₁ other₂ S hS hS₁ hS₂)
  have hGlobal := seidel_rank_ge_from_global_overlap_kernel G hG roots S hS hCenter hPartner v hv hvLeaf hvS
  omega

section FanTriangles

variable (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- Use the fan coordinates at z to select triangles by their pair indices. -/
def fanTriangleRoots {P : Type*} (groups : P ↪ Fin 7) : TriangleRoots P ↪ V where
  toFun
    | none => z
    | some (i, b) => (fanCoords G hG z (groups i, b)).val
  inj' := by
    intro x y h
    cases x with
    | none =>
        cases y with
        | none => rfl
        | some q =>
            have ha := fan_adj G (fanCoords G hG z (groups q.1, q.2))
            change z = (fanCoords G hG z (groups q.1, q.2)).val at h
            rw [← h] at ha
            exact (G.irrefl ha).elim
    | some p =>
        cases y with
        | none =>
            have ha := fan_adj G (fanCoords G hG z (groups p.1, p.2))
            change (fanCoords G hG z (groups p.1, p.2)).val = z at h
            rw [h] at ha
            exact (G.irrefl ha).elim
        | some q =>
            have he := (fanCoords G hG z).injective (Subtype.ext h)
            exact congrArg some (Prod.ext (groups.injective (congrArg Prod.fst he))
              (congrArg (fun s : Fin 7 × Bool => s.2) he))

private theorem fanTriangleRoots_center {P : Type*} (groups : P ↪ Fin 7) (p : P × Bool) :
    G.Adj (fanTriangleRoots G hG z groups none) (fanTriangleRoots G hG z groups (some p)) :=
  fan_adj G _

private theorem fanTriangleRoots_partner {P : Type*} (groups : P ↪ Fin 7) (p : P × Bool) :
    G.Adj (fanTriangleRoots G hG z groups (some p))
      (fanTriangleRoots G hG z groups (some (partner p))) :=
  (fanPairing_adj G hG z _ _).mpr (fanCoords_partner G hG z (groups p.1) p.2)

/-- Exterior vertices with neither fan label in a selected group. -/
def triangleGroupExterior (groups : Finset (Fin 7)) : Finset V :=
  (disjointExterior G z hG groups).map (⟨Subtype.val, Subtype.val_injective⟩ : Outer G z ↪ V)

private theorem sharedExterior_fanTriangleRoots {P : Type*} [Fintype P] (groups : P ↪ Fin 7) :
    sharedExterior G (fanTriangleRoots G hG z groups) =
      triangleGroupExterior G hG z (Finset.univ.map groups) := by
  ext v
  constructor
  · intro hv
    have hAway := (mem_sharedExterior G _).mp hv
    let w : Outer G z := ⟨v, (mem_exterior G).mpr (hAway none)⟩
    refine Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩, rfl⟩
    intro g hg hi
    obtain ⟨a, ha, hGroup⟩ := Finset.mem_image.mp hg
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hi
    obtain ⟨⟨j, b⟩, rfl⟩ := (fanCoords G hG z).surjective a
    rw [fanGroup_coords] at hGroup
    rw [hGroup, ← hi] at ha
    exact (hAway (some (i, b))).2 ((mem_labelsAt G z v _).mp ha).symm
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    have hExt := (mem_exterior G).mp w.property
    have hDis := Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2
    apply (mem_sharedExterior G _).mpr
    intro i
    cases i with
    | none => exact hExt
    | some p =>
        let a := fanCoords G hG z (groups p.1, p.2)
        constructor
        · intro he
          change a.val = w.val at he
          exact hExt.2 (he ▸ fan_adj G a)
        · intro ha
          exact hDis (a := groups p.1)
            (Finset.mem_image.mpr ⟨a, (mem_labelsAt G z w.val a).mpr ha.symm, fanGroup_coords G z hG _ _⟩)
            (Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, rfl⟩)

private def twoGroupIndices (i j : Fin 7) (hij : i ≠ j) : Fin 2 ↪ Fin 7 where
  toFun k := if k = 0 then i else j
  inj' := by
    intro a b h
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem map_twoGroupIndices (i j : Fin 7) (hij : i ≠ j) :
    Finset.univ.map (twoGroupIndices i j hij) = {i, j} := by
  ext k
  rw [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, _, rfl⟩
    by_cases h : a = 0 <;> simp [twoGroupIndices, h]
  · rintro (rfl | rfl)
    · exact ⟨0, Finset.mem_univ _, by simp [twoGroupIndices]⟩
    · exact ⟨1, Finset.mem_univ _, by simp [twoGroupIndices]⟩

def twoFanTriangleRoots (i j : Fin 7) (hij : i ≠ j) : TriangleRoots (Fin 2) ↪ V :=
  fanTriangleRoots G hG z (twoGroupIndices i j hij)

theorem sharedExterior_twoFanTriangleRoots (i j : Fin 7) (hij : i ≠ j) :
    sharedExterior G (twoFanTriangleRoots G hG z i j hij) = triangleGroupExterior G hG z {i, j} := by
  rw [twoFanTriangleRoots, sharedExterior_fanTriangleRoots, map_twoGroupIndices]

theorem disjointExterior_union_eq (I J : Finset (Fin 7)) :
    disjointExterior G z hG (I ∪ J) =
      disjointExterior G z hG I ∩ disjointExterior G z hG J := by
  ext w
  simp [disjointExterior, Finset.disjoint_union_right]

private theorem triangleGroupExterior_union (I J : Finset (Fin 7)) :
    triangleGroupExterior G hG z (I ∪ J) =
      triangleGroupExterior G hG z I ∩ triangleGroupExterior G hG z J := by
  simp only [triangleGroupExterior, disjointExterior_union_eq G hG z, Finset.map_inter]

theorem triangleGroupExterior_subset {I J : Finset (Fin 7)} (hIJ : I ⊆ J) :
    triangleGroupExterior G hG z J ⊆ triangleGroupExterior G hG z I := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.mono_right hIJ⟩, rfl⟩

/-- Two pairs sharing a triangle have precisely the common exterior of all three on their overlap. -/
theorem three_triangle_exteriors_inter (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) :
    sharedExterior G (twoFanTriangleRoots G hG z i j hij) ∩
      sharedExterior G (twoFanTriangleRoots G hG z i k hik) =
    triangleGroupExterior G hG z {i, j, k} := by
  rw [sharedExterior_twoFanTriangleRoots, sharedExterior_twoFanTriangleRoots, ← triangleGroupExterior_union]
  congr 1
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem card_group_triple (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin 7)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]

private theorem card_three_triangle_core (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (disjointExterior G z hG {i, j, k}).card = 24 := by
  rw [card_disjointExterior_eq, card_group_triple i j k hij hik hjk]
  decide

theorem card_three_triangle_exterior (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triangleGroupExterior G hG z {i, j, k}).card = 24 := by
  rw [triangleGroupExterior, Finset.card_map, card_three_triangle_core G hG z i j k hij hik hjk]

/-- Rank budget for the three exterior windows of three triangles through z,
viewed from the pair on i and j. -/
theorem seidel_rank_ge_from_three_triangle_exteriors
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let roots := twoFanTriangleRoots G hG z i j hij
    let other₁ := twoFanTriangleRoots G hG z i k hik
    let other₂ := twoFanTriangleRoots G hG z j k hjk
    let S := triangleGroupExterior G hG z {i, j, k}
    5 + (exteriorMatrix G roots (-1)).rank +
      2 * (finrank K (overlapKernel G roots S) -
        finrank K (commonOverlapKernel G roots other₁ other₂ S)) ≤ (seidel G).rank := by
  dsimp only
  let S := triangleGroupExterior G hG z {i, j, k}
  let v := fanCoords G hG z (k, false)
  apply seidel_rank_ge_from_overlap_kernels G hG (twoFanTriangleRoots G hG z i j hij)
    (twoFanTriangleRoots G hG z i k hik) (twoFanTriangleRoots G hG z j k hjk) S
    (by rw [sharedExterior_twoFanTriangleRoots]; exact triangleGroupExterior_subset G hG z (by simp))
    (by rw [sharedExterior_twoFanTriangleRoots]; exact triangleGroupExterior_subset G hG z (by simp))
    (by rw [sharedExterior_twoFanTriangleRoots]; exact triangleGroupExterior_subset G hG z (by simp))
    (fanTriangleRoots_center G hG z _) (fanTriangleRoots_partner G hG z _) v.val (fan_adj G v).symm
  · intro p
    let a := fanCoords G hG z (twoGroupIndices i j hij p.1, p.2)
    have hp : twoGroupIndices i j hij p.1 ∈ ({i, j} : Finset (Fin 7)) := by
      rw [← map_twoGroupIndices i j hij]
      exact Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
    have hk : k ∉ ({i, j} : Finset (Fin 7)) := by simp [hik.symm, hjk.symm]
    have hGroup : fanGroup G z hG v ≠ fanGroup G z hG a := by
      intro he
      change fanGroup G z hG (fanCoords G hG z (k, false)) =
        fanGroup G z hG (fanCoords G hG z (twoGroupIndices i j hij p.1, p.2)) at he
      simp only [fanGroup_coords] at he
      exact hk (he.symm ▸ hp)
    change v.val ≠ a.val ∧ ¬G.Adj v.val a.val
    refine ⟨fun he => hGroup (congrArg (fanGroup G z hG) (Subtype.ext he)), ?_⟩
    intro ha
    exact hGroup (by rw [← (fanPairing_adj G hG z v a).mp ha, fanGroup_mate])
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hs
    constructor
    · intro he
      change v.val = w.val at he
      exact ((mem_exterior G).mp w.property).2 (he ▸ fan_adj G v)
    · intro ha
      have hGroup : k ∈ labelGroups G z hG w := Finset.mem_image.mpr
        ⟨v, (mem_labelsAt G z w.val v).mpr ha.symm, fanGroup_coords G z hG _ _⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2 hGroup (by simp)

theorem overlapKernel_eq_common_at_rank_36
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hRank : (seidel G).rank ≤ 36)
    (hLocal : 30 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank) :
    let roots := twoFanTriangleRoots G hG z i j hij
    let other₁ := twoFanTriangleRoots G hG z i k hik
    let other₂ := twoFanTriangleRoots G hG z j k hjk
    let S := triangleGroupExterior G hG z {i, j, k}
    overlapKernel G roots S = commonOverlapKernel G roots other₁ other₂ S := by
  dsimp only
  symm
  apply Submodule.eq_of_le_of_finrank_le (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have h := seidel_rank_ge_from_three_triangle_exteriors G hG z i j k hij hik hjk
  dsimp only at h
  unfold commonOverlapKernel at h
  omega

/-- When the pair rank is within one of its limit, every full kernel vector
also satisfies the rows of another common exterior outside this window. -/
theorem full_window_kernel_cross_equation_of_rank
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
    (hRank : (seidel G).rank ≤ 6 + (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank)
    (v : V)
    (hv : v ∈ sharedExterior G (twoFanTriangleRoots G hG z i k hik) \
      sharedExterior G (twoFanTriangleRoots G hG z i j hij))
    (x : ↥(sharedExterior G (twoFanTriangleRoots G hG z i j hij)) → K)
    (hx : exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1) *ᵥ x = 0) :
    (∑ w : ↥(sharedExterior G (twoFanTriangleRoots G hG z i j hij)),
      (4 - G.adjMatrix K v w.val) * x w) = 0 := by
  classical
  let roots := twoFanTriangleRoots G hG z i j hij
  let other := twoFanTriangleRoots G hG z i k hik
  have hCenter : ∀ p, G.Adj (roots none) (roots (some p)) := fanTriangleRoots_center G hG z _
  have hPartner : ∀ p, G.Adj (roots (some p)) (roots (some (partner p))) :=
    fanTriangleRoots_partner G hG z _
  obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp hv
  have hAway := (mem_sharedExterior G other).mp hIn
  have hOutside : v ≠ roots none ∧ ¬G.Adj v (roots none) :=
    ⟨(hAway none).1.symm, fun he => (hAway none).2 he.symm⟩
  have hLeafNe (p : Fin 2 × Bool) : v ≠ roots (some p) :=
    fun he => hOutside.2 (he.symm ▸ (hCenter p).symm)
  have hExists : ∃ p, G.Adj v (roots (some p)) := by
    by_contra hNo
    apply hOut
    apply (mem_sharedExterior G roots).mpr
    intro u
    cases u with
    | none => exact ⟨hOutside.1.symm, fun he => hOutside.2 he.symm⟩
    | some p => exact ⟨(hLeafNe p).symm, fun he => hNo ⟨p, he.symm⟩⟩
  have hGroup (p : Fin 2 × Bool) (hp : G.Adj v (roots (some p))) : p.1 = 1 := by
    have hNot : p.1 ≠ 0 := by
      rintro he
      obtain ⟨u, b⟩ := p
      change u = 0 at he
      subst u
      have hEq : roots (some (0, b)) = other (some (0, b)) := rfl
      exact (hAway (some (0, b))).2 (hEq ▸ hp.symm)
    omega
  have hSingle : ∃! p, G.Adj v (roots (some p)) := by
    obtain ⟨p, hp⟩ := hExists
    refine ⟨p, hp, ?_⟩
    intro q hq
    have hSame : q.1 = p.1 := (hGroup q hq).trans (hGroup p hp).symm
    by_contra he
    have hBit : q.2 ≠ p.2 := fun hb => he (Prod.ext hSame hb)
    have hOpp : q.2 = !p.2 := Bool.eq_not_of_ne hBit
    have hMate : q = partner p := Prod.ext hSame hOpp
    have hAdj : G.Adj (roots (some p)) (roots (some q)) := hMate.symm ▸ hPartner p
    exact hOutside.1.symm (adjacent_common_unique G hG hAdj (hCenter p).symm (hCenter q).symm hp.symm hq.symm)
  have hLift := full_window_kernel_le_compensatedGramKernel_of_rank G hG roots hCenter hPartner hRank
    (LinearMap.mem_ker.mpr hx)
  have hZero : ((gram G).submatrix id (triangleExteriorFrame G roots)) *ᵥ
      compensatedExterior G roots x = 0 := LinearMap.mem_ker.mp hLift
  have hRow := two_triangles_compensatedExterior_at_single_contact G roots x v hCenter hOutside hSingle
  rw [hZero, Pi.zero_apply] at hRow
  rw [hRow]
  apply Finset.sum_congr rfl
  intro w _
  have hne : v ≠ w.val := fun he => hOut (he.symm ▸ w.property)
  rw [show gram G v w.val = 4 - G.adjMatrix K v w.val by simp [FloodAsymmetrySharedTriangles.gram, hne, sub_eq_add_neg, add_comm]]

/-- The three exterior windows cover the vertices that use at most one
selected group. The remaining vertices use only selected groups. -/
theorem mem_three_windows_or_opposite
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Outer G z) :
    (w ∈ disjointExterior G z hG {i, j} ∨ w ∈ disjointExterior G z hG {i, k} ∨
      w ∈ disjointExterior G z hG {j, k}) ∨
      w ∈ disjointExterior G z hG (Finset.univ \ {i, j, k}) := by
  let I : Finset (Fin 7) := {i, j, k}
  let P := labelGroups G z hG w
  by_cases hSub : P ⊆ I
  · right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun g hg hAway =>
      (Finset.mem_sdiff.mp hAway).2 (hSub hg)⟩
  · left
    have hPairAvoids {a b : Fin 7} (hPair : P = {a, b}) (ha : a ∉ I) :
        w ∈ disjointExterior G z hG {i, j} ∨ w ∈ disjointExterior G z hG {i, k} ∨
          w ∈ disjointExterior G z hG {j, k} := by
      have hAvoid (F : Finset (Fin 7)) (hFI : F ⊆ I) (hb : b ∉ F) : w ∈ disjointExterior G z hG F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩
        intro g hg hF
        change g ∈ P at hg
        rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact ha (hFI hF)
        · exact hb hF
      by_cases hi : b = i
      · exact Or.inr (Or.inr (hAvoid {j, k} (by simp [I]) (by simp [hi, hij, hik])))
      by_cases hj : b = j
      · exact Or.inr (Or.inl (hAvoid {i, k} (by simp [I, Finset.insert_subset_iff]) (by simp [hj, hij.symm, hjk])))
      exact Or.inl (hAvoid {i, j} (by simp [I, Finset.insert_subset_iff]) (by simp [hi, hj]))
    obtain ⟨a, b, _, hPair⟩ := Finset.card_eq_two.mp (card_labelGroups G z hG w)
    have hOutside : a ∉ I ∨ b ∉ I := by
      by_contra! hBoth
      apply hSub
      change P = {a, b} at hPair
      rw [hPair]
      exact Finset.insert_subset_iff.mpr ⟨hBoth.1, Finset.singleton_subset_iff.mpr hBoth.2⟩
    rcases hOutside with ha | hb
    · exact hPairAvoids hPair ha
    · exact hPairAvoids (hPair.trans (Finset.pair_comm _ _)) hb

theorem card_three_triangle_opposite (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (disjointExterior G z hG (Finset.univ \ {i, j, k})).card = 12 := by
  rw [card_disjointExterior_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, card_group_triple i j k hij hik hjk]
  decide

/-- The Schur complement between sets of exterior rows and columns. -/
def exteriorSchurOn (R S : Finset (Outer G z)) : Matrix R S K :=
  (exteriorSchur G z).submatrix Subtype.val Subtype.val

theorem exteriorSchur_entry_of_disjoint_labelGroups (w y : Outer G z)
    (hGroups : Disjoint (labelGroups G z hG w) (labelGroups G z hG y)) :
    exteriorSchur G z w y = 2 - G.adjMatrix K w.val y.val := by
  obtain ⟨a, b, hab, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG w)
  have hGroup (c : Fan G z) (hc : c ∈ labelsAt G z w.val) :
      fanGroup G z hG c ∈ labelGroups G z hG w :=
    Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have ha := hGroup a (by simp [hLabels])
  have hb := hGroup b (by simp [hLabels])
  have hZero (c : Fan G z) (hc : fanGroup G z hG c ∈ labelGroups G z hG w) :
      fanIncidence G z c y = 0 := by
    have hNot : ¬G.Adj c.val y.val := fun he => Finset.disjoint_left.mp hGroups hc
      (Finset.mem_image.mpr ⟨c, (mem_labelsAt G z y.val c).mpr he.symm, rfl⟩)
    simp [fanIncidence, SimpleGraph.adjMatrix_apply, hNot]
  have hne : w.val ≠ y.val := fun he =>
    Finset.disjoint_left.mp hGroups ha ((Subtype.ext he : w = y) ▸ ha)
  have hGram : gram G w.val y.val = 4 - G.adjMatrix K w.val y.val := by
    simp [FloodAsymmetrySharedTriangles.gram, hne, sub_eq_add_neg, add_comm]
  rw [exteriorSchur_entry_of_labels G z hG w y a b hab hLabels, hGram, hZero a ha, hZero b hb,
    hZero _ (by simpa only [fanGroup_mate] using ha), hZero _ (by simpa only [fanGroup_mate] using hb)]
  ring

theorem groups_subset_of_mem_opposite (I : Finset (Fin 7)) {v : Outer G z}
    (hv : v ∈ disjointExterior G z hG (Finset.univ \ I)) : labelGroups G z hG v ⊆ I := by
  intro g hg
  by_contra hNot
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hv).2 hg
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)

theorem exteriorSchurOn_opposite (I : Finset (Fin 7)) :
    exteriorSchurOn G z (disjointExterior G z hG (Finset.univ \ I)) (disjointExterior G z hG I) =
      Matrix.of (fun v w => (2 : K) - G.adjMatrix K v.val.val w.val.val) := by
  ext v w
  have hSubset := groups_subset_of_mem_opposite G hG z I v.property
  exact exteriorSchur_entry_of_disjoint_labelGroups G hG z _ _
    (((Finset.mem_filter.mp w.property).2.mono_right hSubset).symm)

/-- On the common columns, equations from three exteriors and the opposite
adjacency rows are equivalent to all exterior equations. -/
theorem three_triangle_schur_core_kernel_eq
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
    LinearMap.ker ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin =
      LinearMap.ker (exteriorSchurOn G z W₁ S).mulVecLin ⊓
        LinearMap.ker (exteriorSchurOn G z W₂ S).mulVecLin ⊓
        LinearMap.ker (exteriorSchurOn G z W₃ S).mulVecLin ⊓ LinearMap.ker D.mulVecLin := by
  dsimp only
  let S := disjointExterior G z hG {i, j, k}
  let Q := disjointExterior G z hG (Finset.univ \ {i, j, k})
  let B := (exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)
  rw [← exteriorSchurOn_opposite G hG z ({i, j, k} : Finset (Fin 7))]
  apply le_antisymm
  · intro x hx
    have hZero : B *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    have hRows (W : Finset (Outer G z)) : x ∈ LinearMap.ker (exteriorSchurOn G z W S).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext v
      exact congrFun hZero v.val
    exact ⟨⟨⟨hRows _, hRows _⟩, hRows _⟩, hRows Q⟩
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext w
    have hRow (W : Finset (Outer G z)) (hw : w ∈ W)
        (hW : x ∈ LinearMap.ker (exteriorSchurOn G z W S).mulVecLin) : (B *ᵥ x) w = 0 :=
      congrFun (LinearMap.mem_ker.mp hW) ⟨w, hw⟩
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk w with (h₁ | h₂ | h₃) | hQ
    · exact hRow _ h₁ hx.1.1.1
    · exact hRow _ h₂ hx.1.1.2
    · exact hRow _ h₃ hx.1.2
    · exact hRow Q hQ hx.2

/-- The common equations on 24 columns have at least 38 minus the global
Seidel rank independent solutions. -/
theorem three_triangle_schur_core_nullity_add_rank_ge
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    38 ≤ finrank K (LinearMap.ker
      ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin) + (seidel G).rank := by
  dsimp only
  have h := exteriorSchur_column_nullity_add_rank_ge G z hG
    (Subtype.val : disjointExterior G z hG {i, j, k} → Outer G z)
  rw [Fintype.card_coe, card_three_triangle_core G hG z i j k hij hik hjk] at h
  exact h

theorem three_triangle_schur_core_kernel_eq_columns_at_rank_36
    (i j k : Fin 7) (hRank : (seidel G).rank ≤ 36)
    (hCore : 21 ≤ (exteriorSchurOn G z (disjointExterior G z hG {i, j, k})
      (disjointExterior G z hG {i, j, k})).rank) :
    let S := disjointExterior G z hG {i, j, k}
    LinearMap.ker (exteriorSchurOn G z S S).mulVecLin =
      LinearMap.ker ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin := by
  dsimp only
  apply exteriorSchur_principal_kernel_eq_columns G z hG
  change (seidel G).rank ≤ 15 + (exteriorSchurOn G z _ _).rank
  omega

/-- After the three window equations hold the Schur image is supported on
the opposite cut. -/
theorem three_triangle_schur_supported_opposite
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
    ∀ x : S → K, exteriorSchurOn G z W₁ S *ᵥ x = 0 →
      exteriorSchurOn G z W₂ S *ᵥ x = 0 → exteriorSchurOn G z W₃ S *ᵥ x = 0 →
      exteriorSchur G z *ᵥ zeroExtend S x = zeroExtend Q (D *ᵥ x) := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
  intro x h₁ h₂ h₃
  change exteriorSchur G z *ᵥ zeroExtend S x = zeroExtend Q (D *ᵥ x)
  rw [mulVec_zeroExtend]
  funext w
  by_cases hw : w ∈ Q
  · rw [show w = (⟨w, hw⟩ : Q).val from rfl, zeroExtend_apply_coe]
    have hEq : exteriorSchurOn G z Q S = D := exteriorSchurOn_opposite G hG z I
    rw [← hEq]
    rfl
  · rw [zeroExtend_apply_of_notMem _ _ hw]
    have hRow (W : Finset (Outer G z)) (hw : w ∈ W) (hW : exteriorSchurOn G z W S *ᵥ x = 0) :
        (((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)) *ᵥ x) w = 0 :=
      congrFun hW ⟨w, hw⟩
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk w with (hW₁ | hW₂ | hW₃) | hQ
    · exact hRow _ hW₁ h₁
    · exact hRow _ hW₂ h₂
    · exact hRow _ hW₃ h₃
    · exact False.elim (hw hQ)

/-- For a vector satisfying the three windows, the remaining equation values
give an eigenvector supported on the opposite twelve vertices. -/
theorem three_triangle_schur_opposite_residual_eigenvector
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
    ∀ x : S → K, exteriorSchurOn G z W₁ S *ᵥ x = 0 →
      exteriorSchurOn G z W₂ S *ᵥ x = 0 → exteriorSchurOn G z W₃ S *ᵥ x = 0 →
      adjacencyShift G *ᵥ zeroExtend (exterior G z) (zeroExtend Q (D *ᵥ x)) = 0 := by
  dsimp only
  intro x h₁ h₂ h₃
  apply (exterior_eigenvector_iff_zeroExtend G z hG _).mp
  rw [← three_triangle_schur_supported_opposite G hG z i j k hij hik hjk x h₁ h₂ h₃,
    mulVec_mulVec, exteriorShift_mul_exteriorSchur G z hG, zero_mulVec]

theorem sum_three_windows_opposite (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Outer G z → K) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    (∑ w ∈ W₁, f w) + (∑ w ∈ W₂, f w) + (∑ w ∈ W₃, f w) + (∑ w ∈ Q, f w) =
      (∑ w, f w) + 2 * ∑ w ∈ S, f w := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  have hInter {L R : Finset (Fin 7)} (hUnion : L ∪ R = I) :
      disjointExterior G z hG L ∩ disjointExterior G z hG R = S := by
    rw [← disjointExterior_union_eq G hG z, hUnion]
  have h₁₂ : W₁ ∩ W₂ = S := hInter (by
    ext a
    simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have h₁₃ : W₁ ∩ W₃ = S := hInter (by
    ext a
    simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have h₂₃ : W₂ ∩ W₃ = S := hInter (by
    ext a
    simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have hInter₃ : (W₁ ∪ W₂) ∩ W₃ = S := by
    rw [Finset.union_inter_distrib_right, h₁₃, h₂₃, Finset.union_self]
  have hDis (P : Finset (Fin 7)) (hP : P.card = 2) (hPI : P ⊆ I) :
      Disjoint (disjointExterior G z hG P) Q := by
    apply Finset.disjoint_left.mpr
    intro w hW hQ
    have hSubset := groups_subset_of_mem_opposite G hG z I hQ
    have hTag : labelGroups G z hG w ⊆ I \ P := fun a ha =>
      Finset.mem_sdiff.mpr ⟨hSubset ha, fun he =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hW).2 ha he⟩
    have hCount := Finset.card_le_card hTag
    rw [card_labelGroups G z hG w, Finset.card_sdiff_of_subset hPI, hP,
      card_group_triple i j k hij hik hjk] at hCount
    omega
  have hDisjoint : Disjoint (W₁ ∪ W₂ ∪ W₃) Q := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hDis {i, j} (Finset.card_pair hij) (by simp [I, Finset.insert_subset_iff]),
      hDis {i, k} (Finset.card_pair hik) (by simp [I, Finset.insert_subset_iff])⟩,
      hDis {j, k} (Finset.card_pair hjk) (by simp [I])⟩
  have hCover : W₁ ∪ W₂ ∪ W₃ ∪ Q = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk w with (h₁ | h₂ | h₃) | hQ
    · exact Or.inl (Or.inl (Or.inl h₁))
    · exact Or.inl (Or.inl (Or.inr h₂))
    · exact Or.inl (Or.inr h₃)
    · exact Or.inr hQ
  have hSum₁₂ := Finset.sum_union_inter (s₁ := W₁) (s₂ := W₂) (f := f)
  have hSum₃ := Finset.sum_union_inter (s₁ := W₁ ∪ W₂) (s₂ := W₃) (f := f)
  have hTotal := Finset.sum_union (f := f) hDisjoint
  rw [h₁₂] at hSum₁₂
  rw [hInter₃] at hSum₃
  rw [hCover] at hTotal
  change (∑ w ∈ W₁, f w) + (∑ w ∈ W₂, f w) + (∑ w ∈ W₃, f w) + (∑ w ∈ Q, f w) =
    (∑ w, f w) + 2 * ∑ w ∈ S, f w
  linear_combination -hSum₁₂ - hSum₃ - hTotal

private theorem exteriorSchurOn_transpose (R S : Finset (Outer G z)) :
    (exteriorSchurOn G z R S)ᵀ = exteriorSchurOn G z S R := by
  simp only [exteriorSchurOn, Matrix.transpose_submatrix, exteriorSchur_transpose]

private theorem exteriorSchurOn_product_apply (R S : Finset (Outer G z)) (u v : S) :
    (exteriorSchurOn G z S R * exteriorSchurOn G z R S) u v =
      ∑ w ∈ R, exteriorSchur G z u.val w * exteriorSchur G z w v.val := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort R
    (fun w => exteriorSchur G z u.val w * exteriorSchur G z w v.val)]
  rfl

/-- Common-column products from all three windows and the opposite cut are
coupled by the square-zero equation. Each common row occurs in all three windows. -/
theorem three_triangle_schur_core_product_identity (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let B₁ := exteriorSchurOn G z W₁ S
    let B₂ := exteriorSchurOn G z W₂ S
    let B₃ := exteriorSchurOn G z W₃ S
    let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
    B₁ᵀ * B₁ + B₂ᵀ * B₂ + B₃ᵀ * B₃ + Dᵀ * D =
      (2 : K) • (exteriorSchurOn G z S S * exteriorSchurOn G z S S) := by
  dsimp only
  rw [← exteriorSchurOn_opposite G hG z ({i, j, k} : Finset (Fin 7))]
  simp only [exteriorSchurOn_transpose]
  ext u v
  let H := exteriorSchur G z
  have hSum := sum_three_windows_opposite G hG z i j k hij hik hjk (fun w => H u.val w * H w v.val)
  have hZero : (∑ w : Outer G z, H u.val w * H w v.val) = 0 := by
    change (H * H) u.val v.val = 0
    rw [show H * H = 0 from exteriorSchur_mul_self G z hG, Matrix.zero_apply]
  dsimp only at hSum
  rw [hZero, zero_add] at hSum
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exteriorSchurOn_product_apply] using hSum

end FanTriangles

end

end FloodAsymmetryThreeTriangles
end

section

/-!
# The twelve exterior rows opposite a triple

The fan equations determine independent linear combinations of the
opposite rows from the three exterior windows. On their common kernel
the opposite image is isotropic for a six-dimensional form of square determinant.
-/

namespace FloodAsymmetryOppositeCut

open Finset Matrix Module
open FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator
  FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryKernelLift
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- A label named by a retained fan pair and a choice of its endpoint. -/
def selectedLabel (I : Finset (Fin 7)) (a : I × Bool) : Fan G z :=
  fanCoords G hG z (a.1.val, a.2)

theorem selectedLabel_injective (I : Finset (Fin 7)) :
    Function.Injective (selectedLabel G hG z I) := by
  intro a b hab
  have h := (fanCoords G hG z).injective hab
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Fin 7 × Bool => p.2) h)

@[simp] theorem fanGroup_selectedLabel (I : Finset (Fin 7)) (a : I × Bool) :
    fanGroup G z hG (selectedLabel G hG z I a) = a.1.val := by
  simp [selectedLabel]

/-- The incidence of the named fan groups with a set of exterior vertices. -/
def selectedFanIncidence (I : Finset (Fin 7)) (R : Finset (Outer G z)) :
    Matrix (I × Bool) R K :=
  (fanIncidence G z).submatrix (selectedLabel G hG z I) Subtype.val

private theorem selectedFanIncidence_apply (I : Finset (Fin 7)) (R : Finset (Outer G z))
    (a : I × Bool) (q : R) :
    selectedFanIncidence G hG z I R a q = if selectedLabel G hG z I a ∈ labelsAt G z q.val.val then 1 else 0 :=
  fanIncidence_entry G z _ _

private theorem exists_opposite_with_labels (I : Finset (Fin 7)) (a b : I × Bool) (hab : a.1 ≠ b.1) :
    ∃ q : disjointExterior G z hG (Finset.univ \ I),
      labelsAt G z q.val.val = {selectedLabel G hG z I a, selectedLabel G hG z I b} := by
  let u := selectedLabel G hG z I a
  let v := selectedLabel G hG z I b
  have hGroup : fanGroup G z hG u ≠ fanGroup G z hG v := by
    simp only [u, v, fanGroup_selectedLabel]
    exact fun he => hab (Subtype.ext he)
  obtain ⟨q, hq⟩ := exists_outer_with_labels G z hG u v
    (fun he => hGroup (congrArg (fanGroup G z hG) he))
    (fun hAdj => hGroup (by rw [← (fanPairing_adj G hG z u v).mp hAdj, fanGroup_mate]))
  have hIn : q ∈ disjointExterior G z hG (Finset.univ \ I) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩
    intro j hj hNot
    apply (Finset.mem_sdiff.mp hNot).2
    simp only [labelGroups, hq, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, u, v, fanGroup_selectedLabel] at hj
    exact hj.elim (fun he => he.symm ▸ a.1.property) (fun he => he.symm ▸ b.1.property)
  exact ⟨⟨q, hIn⟩, hq⟩

theorem oppositeIncidence_transpose_apply (I : Finset (Fin 7))
    (q : disjointExterior G z hG (Finset.univ \ I)) (a b : I × Bool) (hab : a ≠ b)
    (hLabels : labelsAt G z q.val.val = {selectedLabel G hG z I a, selectedLabel G hG z I b})
    (x : I × Bool → K) :
    ((selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I)))ᵀ *ᵥ x) q =
      x a + x b := by
  simp only [mulVec, dotProduct, transpose_apply, selectedFanIncidence, submatrix_apply,
    fanIncidence_entry, hLabels, Finset.mem_insert, Finset.mem_singleton,
    (selectedLabel_injective G hG z I).eq_iff, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hFilter : (Finset.univ.filter (fun v : I × Bool => v = a ∨ v = b)) = {a, b} := by
    ext v
    simp
  rw [hFilter, Finset.sum_pair hab]

/-- The opposite incidence rows are independent as soon as there are three
selected groups. Pair evaluations on three distinct groups detect any label. -/
theorem oppositeIncidence_rank (I : Finset (Fin 7)) (hI : 3 ≤ I.card) :
    (selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I))).rank = 2 * I.card := by
  let B := selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I))
  have hInj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    have hPair (a b : I × Bool) (hab : a.1 ≠ b.1) : x a + x b = 0 := by
      obtain ⟨q, hq⟩ := exists_opposite_with_labels G hG z I a b hab
      rw [← oppositeIncidence_transpose_apply G hG z I q a b
        (fun he => hab (congrArg Prod.fst he)) hq x]
      exact congrFun hx q
    funext a
    have hOne : ({a.1.val} : Finset (Fin 7)).card < I.card := by simp; omega
    obtain ⟨j, hj, hjNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hOne
    have haj : a.1.val ≠ j := (Finset.notMem_singleton.mp hjNot).symm
    have hTwo : ({a.1.val, j} : Finset (Fin 7)).card < I.card := by
      rw [Finset.card_pair haj]
      omega
    obtain ⟨k, hk, hkNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hTwo
    have hak : a.1.val ≠ k := fun he => hkNot (he ▸ Finset.mem_insert_self _ _)
    have hjk : j ≠ k := fun he => hkNot (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let b : I × Bool := (⟨j, hj⟩, false)
    let c : I × Bool := (⟨k, hk⟩, false)
    have h₁ := hPair a b (fun he => haj (congrArg Subtype.val he))
    have h₂ := hPair a c (fun he => hak (congrArg Subtype.val he))
    have h₃ := hPair b c (fun he => hjk (congrArg Subtype.val he))
    have h := show (2 : K) * x a = 0 by linear_combination h₁ + h₂ - h₃
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have hRank := LinearMap.finrank_range_of_inj hInj
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, Nat.mul_comm] at hRank
  exact hRank

theorem exists_selectedLabel_of_mem_opposite (I : Finset (Fin 7))
    (q : disjointExterior G z hG (Finset.univ \ I)) (u : Fan G z) (hu : u ∈ labelsAt G z q.val.val) :
    ∃ a : I × Bool, selectedLabel G hG z I a = u := by
  have hg := groups_subset_of_mem_opposite G hG z I q.property
    (Finset.mem_image.mpr ⟨u, hu, rfl⟩ : fanGroup G z hG u ∈ labelGroups G z hG q.val)
  obtain ⟨⟨j, b⟩, rfl⟩ := (fanCoords G hG z).surjective u
  simp only [fanGroup_coords] at hg
  exact ⟨(⟨j, hg⟩, b), rfl⟩

theorem oppositeIncidence_column_sum (I : Finset (Fin 7)) :
    (selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I)))ᵀ *ᵥ
        (1 : I × Bool → K) = Function.const _ 2 := by
  funext q
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG q.val)
  obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q u (by simp [hpair])
  obtain ⟨b, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q v (by simp [hpair])
  rw [oppositeIncidence_transpose_apply G hG z I q a b (fun he => huv (congrArg _ he)) hpair]
  change (1 : K) + 1 = 2
  decide

private theorem oppositeIncidence_gram_off_diagonal (I : Finset (Fin 7)) (a b : I × Bool) (hab : a ≠ b) :
    let B := selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I))
    (B * Bᵀ) a b = if a.1 = b.1 then 0 else 1 := by
  dsimp only
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let u := selectedLabel G hG z I a
  let v := selectedLabel G hG z I b
  have huv : u ≠ v := fun h => hab (selectedLabel_injective G hG z I h)
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, selectedFanIncidence_apply]
  change (∑ q : Q, (if u ∈ labelsAt G z q.val.val then (1 : K) else 0) *
    (if v ∈ labelsAt G z q.val.val then 1 else 0)) = _
  by_cases hgroup : a.1 = b.1
  · rw [if_pos hgroup]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hu : u ∈ labelsAt G z q.val.val
    · have hv : v ∉ labelsAt G z q.val.val := fun hm =>
        (ne_group_of_labels G z hG q.val hu hm huv) (by
          simpa only [u, v, fanGroup_selectedLabel] using congrArg Subtype.val hgroup)
      simp [hu, hv]
    · simp [hu]
  · obtain ⟨q, hq⟩ := exists_opposite_with_labels G hG z I a b hgroup
    rw [if_neg hgroup, Finset.sum_eq_single q]
    · simp [hq, u, v]
    · intro w _ hne
      by_cases hu : u ∈ labelsAt G z w.val.val
      · have hv : v ∉ labelsAt G z w.val.val := by
          intro hm
          have he : ({u, v} : Finset (Fan G z)) = labelsAt G z w.val.val := by
            apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hu, by simpa using hm⟩)
            rw [card_labelsAt G z hG w.val, Finset.card_pair huv]
          exact hne (Subtype.ext (labelsAt_injective G z hG (he.symm.trans hq.symm)))
        simp [hu, hv]
      · simp [hu]
    · simp

private def labelPartner {I : Finset (Fin 7)} (a : I × Bool) : I × Bool := (a.1, !a.2)

private def oppositeLabelGram (I : Finset (Fin 7)) : Matrix (I × Bool) (I × Bool) K :=
  (3 : K) • 1 - Matrix.of (fun a b => if labelPartner a = b then 1 else 0) + Matrix.of (fun _ _ => 1)

private theorem oppositeIncidence_gram (I : Finset (Fin 7)) (hI : I.card = 3) :
    let B := selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I))
    B * Bᵀ = oppositeLabelGram I := by
  dsimp only
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let B := selectedFanIncidence G hG z I Q
  let N := B * Bᵀ
  let M := oppositeLabelGram I
  have hSize : Fintype.card (I × Bool) = 6 := by simp [Fintype.card_prod, hI]
  have hOff (a b : I × Bool) (hne : a ≠ b) : N a b = M a b := by
    rw [show N a b = (if a.1 = b.1 then 0 else 1 : K) from
      oppositeIncidence_gram_off_diagonal G hG z I a b hne]
    by_cases he : a.1 = b.1
    · have hBit : b.2 ≠ a.2 := fun hb => hne (Prod.ext he hb.symm)
      have hMate : labelPartner a = b := Prod.ext he (Bool.eq_not_of_ne hBit).symm
      simp [M, oppositeLabelGram, he, hne, hMate]
    · have hNot : labelPartner a ≠ b := by
        intro h
        have hFirst : (labelPartner a).1 = b.1 := congrArg Prod.fst h
        exact he hFirst
      simp [M, oppositeLabelGram, he, hne, hNot]
  have hN (a : I × Bool) : (∑ b, N a b) = 2 * N a a := by
    have hDiag : N a a = ∑ q : Q, B a q := by
      change (B * Bᵀ) a a = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, selectedFanIncidence_apply]
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
    calc
      (∑ b, N a b) = (N *ᵥ 1) a := by simp [mulVec, dotProduct]
      _ = (B *ᵥ Function.const Q 2) a := by
        change ((B * Bᵀ) *ᵥ 1) a = _
        rw [← mulVec_mulVec, oppositeIncidence_column_sum G hG z I]
      _ = 2 * N a a := by
        rw [hDiag, Finset.mul_sum]
        simp only [mulVec, dotProduct, Function.const_apply, mul_comm]
  have hM (a : I × Bool) : (∑ b, M a b) = 2 * M a a := by
    have hMate : labelPartner a ≠ a := fun he => (Bool.not_eq_self a.2).mp (congrArg Prod.snd he)
    simp only [M, oppositeLabelGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, of_apply, Matrix.one_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, hSize, nsmul_eq_mul, if_neg hMate, sub_zero]
    decide
  change N = M
  ext a b
  by_cases he : a = b
  · subst b
    have hDiff : (∑ b, (N a b - M a b)) = N a a - M a a := by
      apply Finset.sum_eq_single a
      · intro b _ hb
        rw [hOff a b hb.symm, sub_self]
      · simp
    rw [Finset.sum_sub_distrib, hN, hM] at hDiff
    linear_combination hDiff
  · exact hOff a b he

private def labelBitBlocks (I : Finset (Fin 7)) : (I ⊕ I) ≃ (I × Bool) where
  toFun := Sum.elim (fun a => (a, false)) (fun a => (a, true))
  invFun a := if a.2 then Sum.inr a.1 else Sum.inl a.1
  left_inv a := by cases a <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases b <;> rfl

private theorem oppositeLabelGram_det (I : Finset (Fin 7)) (hI : I.card = 3) :
    (oppositeLabelGram I).det = 4 := by
  let J : Matrix I I K := Matrix.of (fun _ _ => 1)
  let A : Matrix I I K := (3 : K) • 1 + J
  let B : Matrix I I K := -(1 : Matrix I I K) + J
  let T := fromBlocks A B B A
  let L : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks 1 1 1 (-1)
  let D : Matrix (I ⊕ I) (I ⊕ I) K := fromBlocks (A + B) 0 0 (A - B)
  have hReindex : (oppositeLabelGram I).submatrix (labelBitBlocks I) (labelBitBlocks I) = T := by
    ext u v
    cases u <;> cases v <;>
      simp [labelBitBlocks, T, A, B, J, oppositeLabelGram, labelPartner, Matrix.one_apply]
  have hComm : T * L = L * D := by
    simp [T, L, D, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hCard : Fintype.card I = 3 := by simpa using hI
  have hL : L.det ≠ 0 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_one₁₁, Matrix.one_mul,
      show -(1 : Matrix I I K) - 1 = (-2 : K) • 1 by
        ext a b
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring,
      Matrix.det_smul, Matrix.det_one, mul_one, hCard]
    decide
  have hDet := congrArg Matrix.det hComm
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm L.det D.det] at hDet
  have hTD : T.det = D.det := mul_right_cancel₀ hL hDet
  have hAB : A + B = (2 : K) • (1 + J) := by
    ext a b
    simp only [A, B, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hDiff : A - B = (4 : K) • 1 := by
    ext a b
    simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hJ : (1 + J).det = (4 : K) := by
    have hFactor : J = Matrix.replicateCol Unit (1 : I → K) * Matrix.replicateRow Unit (1 : I → K) := by
      ext a b
      simp [J, Matrix.mul_apply]
    rw [hFactor, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, Pi.one_apply, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul,
      mul_one]
    decide
  rw [← Matrix.det_submatrix_equiv_self (labelBitBlocks I) (oppositeLabelGram I), hReindex, hTD]
  dsimp only [D]
  rw [Matrix.det_fromBlocks_zero₂₁, hAB, hDiff, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, hJ, hCard]
  decide

/-- The opposite label rows have a nonsingular Gram matrix of square determinant. -/
theorem oppositeIncidence_gram_det (I : Finset (Fin 7)) (hI : I.card = 3) :
    let B := selectedFanIncidence G hG z I (disjointExterior G z hG (Finset.univ \ I))
    (B * Bᵀ).det = 4 := by
  dsimp only
  rw [oppositeIncidence_gram G hG z I hI, oppositeLabelGram_det I hI]

/-- A selected label appears twice for each other selected group. -/
theorem oppositeIncidence_row_sum (I : Finset (Fin 7)) (a : I × Bool) :
    let Q := disjointExterior G z hG (univ \ I)
    let B := selectedFanIncidence G hG z I Q
    (∑ q : Q, B a q) = 2 * (I.card : K) - 2 := by
  dsimp only
  let Q := disjointExterior G z hG (univ \ I)
  let B := selectedFanIncidence G hG z I Q
  let N := B * Bᵀ
  have hDiag : N a a = ∑ q : Q, B a q := by
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, B, selectedFanIncidence_apply]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp
  have hN : (∑ b, N a b) = 2 * N a a := by
    calc
      (∑ b, N a b) = (N *ᵥ 1) a := by simp [mulVec, dotProduct]
      _ = (B *ᵥ Function.const Q 2) a := by
        change ((B * Bᵀ) *ᵥ 1) a = _
        rw [← mulVec_mulVec, oppositeIncidence_column_sum G hG z I]
      _ = 2 * N a a := by
        rw [hDiag, Finset.mul_sum]
        simp only [mulVec, dotProduct, Function.const_apply, mul_comm]
  have hOff : (∑ b : I × Bool, (N a b - if a = b then N a a else 0)) =
      ∑ b : I × Bool, if a.1 = b.1 then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : a = b
    · simp [← he]
    · rw [if_neg he, sub_zero]
      exact oppositeIncidence_gram_off_diagonal G hG z I a b he
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, hN] at hOff
  simp only [Finset.mem_univ, if_true] at hOff
  have hSum : (∑ b : I × Bool, (if a.1 = b.1 then 0 else 1 : K)) =
      2 * (I.card : K) - 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    calc
      _ = ∑ b : I, (2 - if a.1 = b then 2 else 0 : K) := by
        apply Finset.sum_congr rfl
        intro b _
        split <;> simp_all
        decide
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp [nsmul_eq_mul, mul_comm]
  rw [← hDiag, ← hSum, ← hOff]
  ring

/-- Each of the six selected labels occurs in four opposite vertices. -/
theorem oppositeIncidence_row_sum_four (I : Finset (Fin 7)) (hI : I.card = 3) (a : I × Bool) :
    let Q := disjointExterior G z hG (univ \ I)
    let B := selectedFanIncidence G hG z I Q
    (∑ q : Q, B a q) = 4 := by
  have h := oppositeIncidence_row_sum G hG z I a
  rw [hI] at h
  exact h

/-- The difference of the two labels of one selected group is an
eigenvector of the opposite label Gram. -/
theorem oppositeIncidence_gram_pair_signal (I : Finset (Fin 7)) (hI : I.card = 3) (a : I) :
    let B := selectedFanIncidence G hG z I (disjointExterior G z hG (univ \ I))
    let u : I × Bool → K := Pi.single (a, false) 1 - Pi.single (a, true) 1
    (B * Bᵀ) *ᵥ u = (4 : K) • u := by
  dsimp only
  rw [oppositeIncidence_gram G hG z I hI, mulVec_sub, mulVec_single_one, mulVec_single_one]
  funext p
  obtain ⟨b, e⟩ := p
  by_cases he : b = a
  · subst b
    cases e <;> simp [oppositeLabelGram, labelPartner] <;> decide
  · cases e <;> simp [oppositeLabelGram, labelPartner, he]

theorem det_gram_is_square {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] (M : Matrix P Q K) (hCard : Fintype.card P = Fintype.card Q) :
    ∃ a : K, (M * Mᵀ).det = a ^ 2 := by
  let e := Fintype.equivOfCardEq hCard
  let T := M.submatrix (id : P → P) e
  have hEq : T * Tᵀ = M * Mᵀ := by
    ext i j
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e (fun q => M i q * M j q)
  refine ⟨T.det, ?_⟩
  rw [← hEq, Matrix.det_mul, Matrix.det_transpose, pow_two]

private theorem det_three_pairing_block (D : Matrix (Fin 3) (Fin 3) K) :
    (fromBlocks (0 : Matrix (Fin 3) (Fin 3) K) 1 1 D).det = 6 := by
  let E : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K := fromBlocks 1 1 0 1
  let T := fromBlocks (0 : Matrix (Fin 3) (Fin 3) K) 1 1 D
  have hProd : E * T = fromBlocks 1 (1 + D) 1 D := by
    simp [E, T, Matrix.fromBlocks_multiply]
  have hUnit : E.det = 1 := by simp [E]
  have hNeg : D - (1 + D) = -(1 : Matrix (Fin 3) (Fin 3) K) := by abel
  have h := congrArg Matrix.det hProd
  rw [Matrix.det_mul, hUnit, one_mul, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul,
    hNeg, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at h
  exact h.trans (by decide)

private theorem three_not_square (a : K) (ha : a ^ 2 = 3) : False := by
  have hne : a ≠ 0 := by
    intro he
    subst a
    exact (by decide : ¬ ((0 : K) ^ 2 = 3)) ha
  have h : (3 : K) ^ 3 = 1 := by
    rw [← ha, ← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hne
  exact (by decide : ¬ ((3 : K) ^ 3 = 1)) h

/-- A three-dimensional isotropic space orthogonal to the six label rows
would force a nonsquare determinant for a square Gram matrix. -/
private theorem finrank_isotropic_le_two {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] (B : Matrix P Q K) (hP : Fintype.card P = 6) (hQ : Fintype.card Q = 12)
    (hGram : (B * Bᵀ).det = 4) (U : Submodule K (Q → K))
    (hBal : U ≤ LinearMap.ker B.mulVecLin)
    (hIso : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ y = 0) :
    finrank K U ≤ 2 := by
  by_contra! hU
  have hThree : 3 ≤ finrank K U := by omega
  let b := Module.finBasis K U
  let e := Fin.castLE hThree
  let C : Matrix (Fin 3) Q K := Matrix.of (fun i q => (b (e i)).val q)
  have hBC : B * Cᵀ = 0 := by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (hBal (b (e j)).property)) i
  have hCC : C * Cᵀ = 0 := by
    ext i j
    exact hIso _ (b (e i)).property _ (b (e j)).property
  have hC : LinearIndependent K C.row := by
    change LinearIndependent K (fun i : Fin 3 => (b (e i)).val)
    exact (b.linearIndependent.comp e (Fin.castLE_injective hThree)).map' U.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hBUnit : IsUnit (B * Bᵀ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hGram]; exact isUnit_iff_ne_zero.mpr (by decide))
  let X := fromRows B C
  have hXT : Function.Injective Xᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    let u : P → K := x ∘ Sum.inl
    let v : Fin 3 → K := x ∘ Sum.inr
    have hSum : Bᵀ *ᵥ u + Cᵀ *ᵥ v = 0 := by
      change (fromRows B C)ᵀ *ᵥ x = 0 at hx
      simpa only [Matrix.transpose_fromRows, Matrix.fromCols_mulVec] using hx
    have hu : u = 0 := by
      have hz := congrArg (fun y => B *ᵥ y) hSum
      have hB0 : (B * Bᵀ) *ᵥ u = 0 := by
        simpa only [mulVec_add, mulVec_mulVec, hBC, zero_mulVec, add_zero, mulVec_zero] using hz
      exact (Matrix.mulVec_injective_iff_isUnit.mpr hBUnit) (hB0.trans (mulVec_zero _).symm)
    have hv : v = 0 := by
      rw [hu, mulVec_zero, zero_add, Matrix.mulVec_transpose] at hSum
      exact (Matrix.vecMul_injective_iff.mpr hC) (hSum.trans (zero_vecMul _).symm)
    funext i
    cases i with
    | inl i => exact congrFun hu i
    | inr i => exact congrFun hv i
  have hSurj : Function.Surjective X.mulVecLin := by
    have hRank := LinearMap.finrank_range_of_inj hXT
    rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_pi] at hRank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, Module.finrank_pi]
    exact hRank
  have hDual (i : Fin 3) : ∃ w : Q → K,
      X *ᵥ w = Sum.elim (0 : P → K) (Pi.single i 1) :=
    hSurj _
  choose w hw using hDual
  let D : Matrix (Fin 3) Q K := Matrix.of w
  have hBD : B * Dᵀ = 0 := by
    ext i j
    exact congrFun (hw j) (Sum.inl i)
  have hCD : C * Dᵀ = 1 := by
    ext i j
    have h := congrFun (hw j) (Sum.inr i)
    change (C * Dᵀ) i j = (Pi.single j (1 : K) : Fin 3 → K) i at h
    rw [h]
    simp [Pi.single_apply, Matrix.one_apply]
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [transpose_mul, transpose_transpose, transpose_one] at h
  let Z := fromRows C D
  have hBZ : B * Zᵀ = 0 := by
    simp [Z, Matrix.transpose_fromRows, hBC, hBD]
  have hZB : Z * Bᵀ = 0 := by
    have h := congrArg Matrix.transpose hBZ
    rwa [transpose_mul, transpose_transpose, transpose_zero] at h
  have hZZ : Z * Zᵀ = fromBlocks 0 1 1 (D * Dᵀ) := by
    simp only [Z, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hCC, hCD, hDC]
  let Y := fromRows B Z
  have hYY : Y * Yᵀ = fromBlocks (B * Bᵀ) 0 0 (fromBlocks 0 1 1 (D * Dᵀ)) := by
    simp only [Y, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hBZ, hZB, hZZ]
  have hCard : Fintype.card (P ⊕ (Fin 3 ⊕ Fin 3)) = Fintype.card Q := by simp [hP, hQ]
  obtain ⟨a, ha⟩ := det_gram_is_square Y hCard
  rw [hYY, Matrix.det_fromBlocks_zero₂₁, hGram, det_three_pairing_block] at ha
  exact three_not_square a (ha.symm.trans (by decide))

/-- Summing the opposite equations with the six fan-label rows gives exactly
the negatives of the corresponding sums in the three windows. -/
theorem three_triangle_opposite_label_equations (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := disjointExterior G z hG (Finset.univ \ I)
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let D : Matrix Q S K := Matrix.of (fun v w => 2 - G.adjMatrix K v.val.val w.val.val)
    selectedFanIncidence G hG z I Q * D +
      selectedFanIncidence G hG z I W₁ * exteriorSchurOn G z W₁ S +
      selectedFanIncidence G hG z I W₂ * exteriorSchurOn G z W₂ S +
      selectedFanIncidence G hG z I W₃ * exteriorSchurOn G z W₃ S = 0 := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  rw [← exteriorSchurOn_opposite G hG z I]
  ext a s
  let b := selectedLabel G hG z I a
  let f : Outer G z → K := fun w => fanIncidence G z b w * exteriorSchur G z w s.val
  have hSum := sum_three_windows_opposite G hG z i j k hij hik hjk f
  have hTotal : (∑ w, f w) = 0 := by
    change (fanIncidence G z * exteriorSchur G z) b s.val = 0
    rw [fanIncidence_mul_exteriorSchur G z hG, Matrix.zero_apply]
  have hCore : (∑ w ∈ disjointExterior G z hG I, f w) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have hNot : b ∉ labelsAt G z w.val := fun he =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp hw).2
        (Finset.mem_image.mpr ⟨b, he, rfl⟩) (by simpa only [b, fanGroup_selectedLabel] using a.1.property)
    simp [f, fanIncidence_entry, hNot]
  dsimp only at hSum
  change (∑ w ∈ disjointExterior G z hG {i, j}, f w) +
    (∑ w ∈ disjointExterior G z hG {i, k}, f w) +
    (∑ w ∈ disjointExterior G z hG {j, k}, f w) +
    (∑ w ∈ disjointExterior G z hG (Finset.univ \ I), f w) =
    (∑ w, f w) + 2 * ∑ w ∈ disjointExterior G z hG I, f w at hSum
  rw [hTotal, hCore, mul_zero, add_zero] at hSum
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
    selectedFanIncidence, exteriorSchurOn, submatrix_apply]
  change (∑ w : disjointExterior G z hG (Finset.univ \ I), f w.val) +
    (∑ w : disjointExterior G z hG {i, j}, f w.val) +
    (∑ w : disjointExterior G z hG {i, k}, f w.val) +
    (∑ w : disjointExterior G z hG {j, k}, f w.val) = 0
  simp only [Finset.sum_coe_sort]
  simpa only [add_assoc, add_left_comm, add_comm] using hSum

/-- Vectors on the common exterior satisfying all three windows. -/
def threeWindowKernel (i j k : Fin 7) :
    Submodule K (disjointExterior G z hG {i, j, k} → K) :=
  let S := disjointExterior G z hG {i, j, k}
  LinearMap.ker (exteriorSchurOn G z (disjointExterior G z hG {i, j}) S).mulVecLin ⊓
    LinearMap.ker (exteriorSchurOn G z (disjointExterior G z hG {i, k}) S).mulVecLin ⊓
    LinearMap.ker (exteriorSchurOn G z (disjointExterior G z hG {j, k}) S).mulVecLin

/-- The values measured by the remaining twelve rows on the three-window kernel. -/
def oppositeResidual (i j k : Fin 7) :
    threeWindowKernel G hG z i j k →ₗ[K] (disjointExterior G z hG (Finset.univ \ {i, j, k}) → K) :=
  (exteriorSchurOn G z (disjointExterior G z hG (Finset.univ \ {i, j, k}))
    (disjointExterior G z hG {i, j, k})).mulVecLin.domRestrict (threeWindowKernel G hG z i j k)

private theorem dot_zeroExtend {T : Type*} [Fintype T] [DecidableEq T]
    (W : Finset T) (x y : W → K) :
    zeroExtend W x ⬝ᵥ zeroExtend W y = x ⬝ᵥ y := by
  unfold dotProduct
  have h := Finset.sum_subset (s₁ := W) (s₂ := Finset.univ) (f := fun q =>
    zeroExtend W x q * zeroExtend W y q) (Finset.subset_univ _) (fun q _ hq => by simp [hq])
  rw [← h, ← Finset.sum_coe_sort]
  simp only [zeroExtend_apply_coe]

/-- The opposite rows add at most two independent conditions on the common
kernel of the three windows. -/
theorem three_triangle_oppositeResidual_rank_le_two (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (LinearMap.range (oppositeResidual G hG z i j k)) ≤ 2 := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let B := selectedFanIncidence G hG z I Q
  let H := exteriorSchur G z
  let R := oppositeResidual G hG z i j k
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hP : Fintype.card (I × Bool) = 6 := by simp [Fintype.card_prod, hI]
  have hQ : Fintype.card Q = 12 := by
    rw [Fintype.card_coe]
    exact card_three_triangle_opposite G hG z i j k hij hik hjk
  have hSupp (x : threeWindowKernel G hG z i j k) :
      H *ᵥ zeroExtend S x.val = zeroExtend Q (R x) := by
    have h := three_triangle_schur_supported_opposite G hG z i j k hij hik hjk x.val
      (LinearMap.mem_ker.mp x.property.1.1) (LinearMap.mem_ker.mp x.property.1.2)
      (LinearMap.mem_ker.mp x.property.2)
    rw [← exteriorSchurOn_opposite G hG z I] at h
    exact h
  apply finrank_isotropic_le_two B hP hQ (oppositeIncidence_gram_det G hG z I hI)
  · rintro _ ⟨x, rfl⟩
    have h₁ : exteriorSchurOn G z W₁ S *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property.1.1
    have h₂ : exteriorSchurOn G z W₂ S *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property.1.2
    have h₃ : exteriorSchurOn G z W₃ S *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property.2
    have hEq := three_triangle_opposite_label_equations G hG z i j k hij hik hjk
    dsimp only at hEq
    rw [← exteriorSchurOn_opposite G hG z I] at hEq
    change B * exteriorSchurOn G z Q S +
      selectedFanIncidence G hG z I W₁ * exteriorSchurOn G z W₁ S +
      selectedFanIncidence G hG z I W₂ * exteriorSchurOn G z W₂ S +
      selectedFanIncidence G hG z I W₃ * exteriorSchurOn G z W₃ S = 0 at hEq
    have hVec := congrArg (fun M : Matrix (I × Bool) S K => M *ᵥ x.val) hEq
    apply LinearMap.mem_ker.mpr
    change B *ᵥ (exteriorSchurOn G z Q S *ᵥ x.val) = 0
    simpa only [add_mulVec, ← mulVec_mulVec, h₁, h₂, h₃, mulVec_zero, add_zero, zero_mulVec] using hVec
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← dot_zeroExtend Q, ← hSupp x, ← hSupp y, dotProduct_mulVec,
      ← mulVec_transpose, exteriorSchur_transpose, mulVec_mulVec, exteriorSchur_mul_self G z hG,
      zero_mulVec, zero_dotProduct]

/-- The decrease in nullity from adding the opposite cut is the rank of the
residual map on the three-window kernel. -/
theorem threeWindowKernel_finrank (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    finrank K (threeWindowKernel G hG z i j k) =
      finrank K (LinearMap.ker ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin) +
      finrank K (LinearMap.range (oppositeResidual G hG z i j k)) := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (Finset.univ \ I)
  let U := threeWindowKernel G hG z i j k
  let R := oppositeResidual G hG z i j k
  let L := LinearMap.ker ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin
  let E := exteriorSchurOn G z Q S
  have hAll : L = U ⊓ LinearMap.ker E.mulVecLin := by
    have h := three_triangle_schur_core_kernel_eq G hG z i j k hij hik hjk
    dsimp only at h
    rw [← exteriorSchurOn_opposite G hG z I] at h
    exact h
  have hLe : L ≤ U := by rw [hAll]; exact inf_le_left
  have hKer : LinearMap.ker R = L.comap U.subtype := by
    ext x
    change x.val ∈ LinearMap.ker E.mulVecLin ↔ x.val ∈ L
    rw [hAll, Submodule.mem_inf, and_iff_right x.property]
  have hNull : finrank K (LinearMap.ker R) = finrank K L := by
    rw [hKer]
    exact (Submodule.comapSubtypeEquivOfLe hLe).finrank_eq
  have hRank := LinearMap.finrank_range_add_finrank_ker R
  rw [hNull, add_comm] at hRank
  exact hRank.symm

/-- Rank needed by the principal block, failures in the three windows,
and the independent opposite failures after the windows have been imposed. -/
theorem three_triangle_schur_rank_from_window_and_opposite_failures (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let Hₛ := exteriorSchurOn G z S S
    let dWindows := finrank K (LinearMap.ker Hₛ.mulVecLin) - finrank K (threeWindowKernel G hG z i j k)
    let dOpposite := finrank K (LinearMap.range (oppositeResidual G hG z i j k))
    14 + Hₛ.rank + 2 * (dWindows + dOpposite) ≤ (seidel G).rank := by
  dsimp only
  let S := disjointExterior G z hG {i, j, k}
  let W := disjointExterior G z hG {i, j}
  let U := threeWindowKernel G hG z i j k
  let R := oppositeResidual G hG z i j k
  let A := exteriorSchurOn G z S S
  let T := (exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)
  have hSW : S ⊆ W := fun _ hs => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.mono_right (by
      show ({i, j} : Finset (Fin 7)) ⊆ {i, j, k}
      simp [Finset.insert_subset_iff])⟩
  have hLocal : U ≤ LinearMap.ker A.mulVecLin := by
    intro x hx
    have hW : exteriorSchurOn G z W S *ᵥ x = 0 := LinearMap.mem_ker.mp hx.1.1
    apply LinearMap.mem_ker.mpr
    funext s
    have hRow := congrFun hW (⟨s.val, hSW s.property⟩ : W)
    change (∑ q : S, exteriorSchur G z s.val q.val * x q) = 0 at hRow ⊢
    exact hRow
  have hDim := Submodule.finrank_mono hLocal
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hT := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  have hSplit := threeWindowKernel_finrank G hG z i j k hij hik hjk
  have h := exteriorSchur_column_rank_bound G z hG (Subtype.val : S → Outer G z) id
  change A.rank + finrank K (LinearMap.ker A.mulVecLin) = _ at hA
  change T.rank + finrank K (LinearMap.ker T.mulVecLin) = _ at hT
  change finrank K U = finrank K (LinearMap.ker T.mulVecLin) + finrank K (LinearMap.range R) at hSplit
  change 14 + 2 * T.rank ≤ (seidel G).rank + A.rank at h
  change 14 + A.rank + 2 * (finrank K (LinearMap.ker A.mulVecLin) - finrank K U +
    finrank K (LinearMap.range R)) ≤ (seidel G).rank
  have hArithmetic {t c n a w k d r : ℕ} (ha : t + a = n) (hc : c + k = n)
      (hw : w = k + d) (hle : w ≤ a) (hr : 14 + 2 * c ≤ r + t) :
      14 + t + 2 * (a - w + d) ≤ r := by omega
  exact hArithmetic hA hT hSplit hDim h

theorem seidel_rank_ge_37_of_two_opposite_failures (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCore : 19 ≤ (exteriorSchurOn G z (disjointExterior G z hG {i, j, k})
      (disjointExterior G z hG {i, j, k})).rank)
    (hOpposite : 2 ≤ finrank K (LinearMap.range (oppositeResidual G hG z i j k))) :
    37 ≤ (seidel G).rank := by
  have h := three_triangle_schur_rank_from_window_and_opposite_failures G hG z i j k hij hik hjk
  dsimp only at h
  omega

end

end FloodAsymmetryOppositeCut
end

section

/-!
# Rank from two exterior fibres of a triangle

The exterior Schur block on one fibre is a sum of two matching matrices
and a constant matrix. The second fibre detects at least half of the
centered kernel directions of the first.
-/

namespace FloodAsymmetryAdjacentRoots

open Matrix Module Finset
open FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator FloodAsymmetryKernelLift
open FloodAsymmetryThreeTriangles (exteriorSchurOn)
open FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover
open FloodAsymmetryFiberDefects FloodAsymmetryPairings
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section Matching

variable {I : Type*} [Fintype I]

private def permute (e : Equiv.Perm I) : Module.End K (I → K) :=
  LinearMap.funLeft K K e

private def matchingPerm (p : Pairing I) : Equiv.Perm I :=
  ⟨p.partner, p.partner, p.involutive, p.involutive⟩

private abbrev matchOp (p : Pairing I) : Module.End K (I → K) :=
  permute (matchingPerm p)

private def sumCoordinates : (I → K) →ₗ[K] K := ∑ i : I, LinearMap.proj i

@[simp] private theorem sumCoordinates_apply (x : I → K) :
    sumCoordinates x = ∑ i, x i := by simp [sumCoordinates]

/-- The kernel of the sum of the two matching operators. -/
def matchingKernel (p q : Pairing I) : Submodule K (I → K) :=
  LinearMap.ker (matchOp p + matchOp q)

omit [Fintype I] in
private theorem mem_matchingKernel (p q : Pairing I) (x : I → K) :
    x ∈ matchingKernel p q ↔ ∀ j, x (p.partner j) + x (q.partner j) = 0 := by
  rw [matchingKernel, LinearMap.mem_ker]
  exact funext_iff

private theorem matchingKernel_sum_zero (p q : Pairing I) {x : I → K}
    (hx : x ∈ matchingKernel p q) : ∑ i, x i = 0 := by
  have h : (∑ i, (x (p.partner i) + x (q.partner i))) = ∑ _ : I, (0 : K) :=
    sum_congr rfl (fun i _ => (mem_matchingKernel p q x).mp hx i)
  rw [sum_add_distrib, sum_const_zero,
    show (∑ i, x (p.partner i)) = ∑ i, x i from Equiv.sum_comp (matchingPerm p) x,
    show (∑ i, x (q.partner i)) = ∑ i, x i from Equiv.sum_comp (matchingPerm q) x,
    ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

omit [Fintype I] in
private theorem matchOp_mem_matchingKernel (p q : Pairing I) {x : I → K}
    (hx : x ∈ matchingKernel p q) : matchOp p x ∈ matchingKernel p q := by
  rw [mem_matchingKernel] at hx ⊢
  intro i
  change x (p.partner (p.partner i)) + x (p.partner (q.partner i)) = 0
  rw [p.involutive]
  have h := hx (q.partner i)
  rw [q.involutive i] at h
  exact (add_comm _ _).trans h

private theorem dotProduct_permute (e : Equiv.Perm I) (x y : I → K) :
    dotProduct (permute e x) (permute e y) = dotProduct x y :=
  Equiv.sum_comp e (fun i => x i * y i)

private theorem dotProduct_matchOp (p : Pairing I) (x y : I → K) :
    dotProduct (matchOp p x) y = dotProduct x (matchOp p y) := by
  have h : matchOp p (matchOp p y) = y := funext fun i => congrArg y (p.involutive i)
  have he := dotProduct_permute (matchingPerm p) x (matchOp p y)
  change dotProduct (matchOp p x) (matchOp p (matchOp p y)) = _ at he
  simpa only [h] using he

/-- A nonzero matching-kernel vector pairs nontrivially with its
restriction to any nonzero pair of opposite values that it takes. -/
private theorem matchingKernel_dot_nondegenerate (p q : Pairing I)
    (hCard : Fintype.card I = 12) :
    (LinearMap.BilinForm.restrict (dotProductBilin K K) (matchingKernel p q)).Nondegenerate := by
  classical
  suffices hLeft :
      (LinearMap.BilinForm.restrict (dotProductBilin K K) (matchingKernel p q)).SeparatingLeft by
    exact ⟨hLeft, fun x hx => hLeft x (fun y => (dotProduct_comm _ _).trans (hx y))⟩
  intro x hOrth
  apply Subtype.ext
  by_contra hNonzero
  obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact hNonzero (funext h)
  let a := x.val i
  let A := univ.filter (fun j : I => x.val j = a)
  let B := univ.filter (fun j : I => x.val j = -a)
  let S := A ∪ B
  have hOpp (j : I) : x.val (q.partner j) = -x.val (p.partner j) :=
    eq_neg_of_add_eq_zero_right ((mem_matchingKernel p q x.val).mp x.property j)
  let e := (matchingPerm p).trans (matchingPerm q)
  have he (j : I) : x.val (e j) = -x.val j := by
    change x.val (q.partner (p.partner j)) = -x.val j
    rw [hOpp, p.involutive]
  have hMap : A.map e.toEmbedding = B := by
    ext j
    simp only [A, B, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rw [he, hl]
    · intro hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      have h := he (e.symm j)
      rw [e.apply_symm_apply, hj, neg_inj] at h
      exact h.symm
  have hCards : A.card = B.card := by rw [← hMap, card_map]
  have hDisjoint : Disjoint A B := by
    apply disjoint_left.mpr
    intro j hj hj'
    have hp : x.val j = a := (mem_filter.mp hj).2
    have hm : x.val j = -a := (mem_filter.mp hj').2
    have hz : (2 : K) * a = 0 := by
      have heq := hp.symm.trans hm
      linear_combination heq
    exact hi ((mul_eq_zero.mp hz).resolve_left (by decide))
  have hEven : S.card = 2 * A.card := by
    rw [show S = A ∪ B from rfl, card_union_of_disjoint hDisjoint, ← hCards, two_mul]
  have hPos : 0 < S.card := card_pos.mpr ⟨i, mem_union_left B (by simp [A, a])⟩
  have hLe : S.card ≤ 12 := (card_le_univ S).trans_eq hCard
  have hUnit : (S.card : K) ≠ 0 := by
    change (S.card : ZMod 7) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff S.card 7]
    omega
  let y (j : I) := if j ∈ S then x.val j else 0
  have hy : y ∈ matchingKernel p q := by
    rw [mem_matchingKernel]
    intro j
    have hMem : q.partner j ∈ S ↔ p.partner j ∈ S := by
      simp only [S, A, B, mem_union, mem_filter, mem_univ, true_and, hOpp,
        neg_eq_iff_eq_neg, neg_neg]
      exact or_comm
    by_cases hj : p.partner j ∈ S
    · simp only [y, if_pos hj, if_pos (hMem.mpr hj)]
      exact (mem_matchingKernel p q x.val).mp x.property j
    · have hq : q.partner j ∉ S := fun h => hj (hMem.mp h)
      simp only [y, if_neg hj, if_neg hq, zero_add]
  have hDot : dotProduct x.val y = (S.card : K) * a ^ 2 := by
    unfold dotProduct
    simp_rw [y, mul_ite, mul_zero, ← sum_filter]
    rw [show (univ.filter (fun j => j ∈ S)) = S by ext j; simp]
    calc
      _ = ∑ _ ∈ S, a ^ 2 := by
        apply sum_congr rfl
        intro j hj
        rcases mem_union.mp hj with hj | hj
        · rw [(mem_filter.mp hj).2, pow_two]
        · rw [(mem_filter.mp hj).2, pow_two, neg_mul_neg]
      _ = _ := by simp
  have hz := hOrth ⟨y, hy⟩
  change dotProduct x.val y = 0 at hz
  exact (mul_ne_zero hUnit (pow_ne_zero _ hi)) (hDot.symm.trans hz)

private def acrossMap (p : Pairing I) (e : Equiv.Perm I) : Module.End K (I → K) :=
  (3 : K) • LinearMap.id + matchOp p + permute e

private def differenceMap (p : Pairing I) : Module.End K (I → K) :=
  (2 : K) • LinearMap.id - matchOp p

omit [Fintype I] in
private theorem differenceMap_injective (p : Pairing I) :
    Function.Injective (differenceMap p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h (i : I) : x (p.partner i) = 2 * x i := by
    have h0 := congrFun (LinearMap.mem_ker.mp hx) i
    change 2 * x i - x (p.partner i) = 0 at h0
    exact (sub_eq_zero.mp h0).symm
  funext i
  have hi := h (p.partner i)
  rw [p.involutive, h i] at hi
  have h3 : (3 : K) * x i = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp h3).resolve_left (by decide)

private theorem invisible_dot_difference (p : Pairing I) (e : Equiv.Perm I)
    {x y : I → K} (hx : acrossMap p e x = 0) (hy : acrossMap p e y = 0) :
    dotProduct x (differenceMap p y) = 0 := by
  let U (v : I → K) := (3 : K) • v + matchOp p v
  have hU {v : I → K} (hv : acrossMap p e v = 0) : U v = -permute e v :=
    eq_neg_of_add_eq_zero_left hv
  have hSame : dotProduct (U x) (U y) = dotProduct x y := by
    rw [hU hx, hU hy, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_permute]
  have hExpand : dotProduct (U x) (U y) =
      (10 : K) * dotProduct x y + 6 * dotProduct x (matchOp p y) := by
    simp only [U, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_matchOp p x y,
      show dotProduct (matchOp p x) (matchOp p y) = dotProduct x y from
        dotProduct_permute (matchingPerm p) x y]
    ring
  change dotProduct x ((2 : K) • y - matchOp p y) = 0
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hTwo : (10 : K) - 1 = 2 := by decide
  have hSix : (6 : K) = -1 := by decide
  linear_combination hExpand.symm + hSame -
    hTwo * dotProduct x y - hSix * dotProduct x (matchOp p y)

/-- The companion fibre detects at least half the centered kernel of
the first fibre. -/
private theorem matchingKernel_rank_across (p q : Pairing I) (e : Equiv.Perm I)
    (hCard : Fintype.card I = 12) :
    finrank K (matchingKernel p q) ≤
      2 * finrank K ((acrossMap p e).domRestrict (matchingKernel p q)).range := by
  let R := matchingKernel p q
  let L := (acrossMap p e).domRestrict R
  let N := L.ker
  let B := LinearMap.BilinForm.restrict (dotProductBilin K K) R
  have hB : B.Nondegenerate := matchingKernel_dot_nondegenerate p q hCard
  let d : R →ₗ[K] R := ((differenceMap p).domRestrict R).codRestrict R (by
    intro x
    exact R.sub_mem (R.smul_mem (2 : K) x.property)
      (matchOp_mem_matchingKernel p q x.property))
  let dN := d.domRestrict N
  have hInj : Function.Injective dN := by
    intro x y h
    exact Subtype.ext (Subtype.ext (differenceMap_injective p (congrArg Subtype.val h)))
  have hRange : dN.range ≤ B.orthogonal N := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change dotProduct y.val (differenceMap p x.val.val) = 0
    exact invisible_dot_difference p e (LinearMap.mem_ker.mp hy)
      (LinearMap.mem_ker.mp x.property)
  have hDim := Submodule.finrank_mono hRange
  rw [LinearMap.finrank_range_of_inj hInj, LinearMap.BilinForm.finrank_orthogonal hB] at hDim
  have hL := LinearMap.finrank_range_add_finrank_ker L
  change finrank K R ≤ 2 * finrank K L.range
  change finrank K N ≤ finrank K R - finrank K N at hDim
  change _ + finrank K N = _ at hL
  omega

private theorem matchingKernel_le_diagonal_kernel (D : Matrix I I K) (p q : Pairing I)
    (hD : ∀ (x : I → K) i, (D *ᵥ x) i =
      -(∑ j, x j) - x (p.partner i) - x (q.partner i)) :
    matchingKernel p q ≤ LinearMap.ker D.mulVecLin := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext i
  change (D *ᵥ x) i = 0
  rw [hD, matchingKernel_sum_zero p q hx]
  have h := (mem_matchingKernel p q x).mp hx i
  linear_combination -h

private theorem diagonal_rank_add_matching_nullity (D : Matrix I I K) (p q : Pairing I)
    (hCard : Fintype.card I = 12)
    (hD : ∀ (x : I → K) i, (D *ᵥ x) i =
      -(∑ j, x j) - x (p.partner i) - x (q.partner i)) :
    D.rank + finrank K (matchingKernel p q) = 11 := by
  let R := matchingKernel p q
  let T := LinearMap.ker D.mulVecLin
  let s := sumCoordinates.domRestrict T
  have hR : R ≤ T := matchingKernel_le_diagonal_kernel D p q hD
  have hConst (c : K) : Function.const I c ∈ T := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (D *ᵥ Function.const I c) i = 0
    rw [hD]
    simp only [Function.const_apply, sum_const, card_univ, hCard, nsmul_eq_mul]
    rw [show ((12 : ℕ) : K) = -2 by decide]
    ring
  have hSurj : Function.Surjective s := by
    intro a
    refine ⟨⟨Function.const I (3 * a), hConst _⟩, ?_⟩
    change sumCoordinates (Function.const I (3 * a)) = a
    rw [sumCoordinates_apply]
    simp only [Function.const_apply, sum_const, card_univ, hCard, nsmul_eq_mul]
    rw [← mul_assoc, show ((12 : ℕ) : K) * 3 = 1 by decide, one_mul]
  have hKer : s.ker = R.comap T.subtype := by
    ext x
    constructor
    · intro hx
      change x.val ∈ matchingKernel p q
      rw [mem_matchingKernel]
      have hs : (∑ j, x.val j) = 0 := by
        simpa only [s, LinearMap.domRestrict_apply, sumCoordinates_apply] using
          LinearMap.mem_ker.mp hx
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp x.property) i
      change (D *ᵥ x.val) i = 0 at hi
      rw [hD, hs] at hi
      linear_combination -hi
    · intro hx
      apply LinearMap.mem_ker.mpr
      change sumCoordinates x.val = 0
      rw [sumCoordinates_apply]
      exact matchingKernel_sum_zero p q hx
  have hDimT := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  change D.rank + finrank K T = finrank K (I → K) at hDimT
  rw [Module.finrank_fintype_fun_eq_card, hCard] at hDimT
  have hDimS := LinearMap.finrank_range_add_finrank_ker s
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self, hKer,
    (Submodule.comapSubtypeEquivOfLe hR).finrank_eq] at hDimS
  change D.rank + finrank K R = 11
  omega

private theorem paired_block_rank_ge (M : Matrix (I ⊕ I) (I ⊕ I) K) (hSymm : Mᵀ = M)
    (p q : Pairing I) (e : Equiv.Perm I) (hCard : Fintype.card I = 12)
    (hD : ∀ (x : I → K) i, ((M.submatrix Sum.inl Sum.inl) *ᵥ x) i =
      -(∑ j, x j) - x (p.partner i) - x (q.partner i))
    (hC : ∀ (x : I → K) i, ((M.submatrix Sum.inr Sum.inl) *ᵥ x) i =
      (∑ j, x j) - 3 * x i - x (p.partner i) - x (e i)) :
    11 ≤ M.rank := by
  let D := M.submatrix Sum.inl Sum.inl
  let T := LinearMap.ker D.mulVecLin
  let R := matchingKernel p q
  let L := ((M.submatrix id Sum.inl).mulVecLin.domRestrict T)
  let C := (acrossMap p e).domRestrict R
  let π := LinearMap.funLeft K K (Sum.inr : I → I ⊕ I)
  have hR : R ≤ T := matchingKernel_le_diagonal_kernel D p q hD
  have hMap : (π.comp L).comp (Submodule.inclusion hR) = -C := by
    apply LinearMap.ext
    intro x
    funext i
    change ((M.submatrix Sum.inr Sum.inl) *ᵥ x.val) i =
      -(3 * x.val i + x.val (p.partner i) + x.val (e i))
    rw [hC, matchingKernel_sum_zero p q x.property]
    ring
  have hRange : finrank K C.range ≤ finrank K L.range := by
    rw [← LinearMap.range_neg, ← hMap]
    refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hRank := symmetric_principal_rank_with_kernel_failures M hSymm (Sum.inl : I → I ⊕ I)
  change D.rank + 2 * finrank K L.range ≤ M.rank at hRank
  have hVisibility := matchingKernel_rank_across p q e hCard
  change finrank K R ≤ 2 * finrank K C.range at hVisibility
  have hDiag := diagonal_rank_add_matching_nullity D p q hCard hD
  change D.rank + finrank K R = 11 at hDiag
  omega

end Matching

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (z : V) (hG : G.IsSRGWith 99 14 1 2)

private abbrev mate := (fanPairing G hG z).partner
private abbrev Labels (a : Fan G z) := FiberLabels G z hG a

private theorem fiberLabels_card (a : Fan G z) : Fintype.card (Labels G z hG a) = 12 := by
  let f (s : Labels G z hG a) : ↥(fanFiber G z a.val) :=
    ⟨(fiberVertex G z hG a s).val,
      (mem_fanFiber G).mpr ⟨(mem_exterior G).mp (fiberVertex G z hG a s).property,
        (fiberVertex_adj_first G z hG a s).symm⟩⟩
  have hInj : Function.Injective f := by
    intro s t h
    exact fiberVertex_injective G z hG a
      (Subtype.ext (congrArg (fun u : ↥(fanFiber G z a.val) => u.val) h))
  have hSurj : Function.Surjective f := by
    intro u
    have hu := (mem_fanFiber G).mp u.property
    let v : Outer G z := ⟨u.val, (mem_exterior G).mpr hu.1⟩
    obtain ⟨s, hs⟩ := exists_fiberVertex_of_adj G z hG a v hu.2.symm
    exact ⟨s, Subtype.ext (congrArg (fun w : Outer G z => w.val) hs)⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hInj, hSurj⟩)
  rwa [Fintype.card_coe, fanFiber_card G z hG a] at hc

/-- The two exterior fibres of a triangle through the root, with the
same second-label coordinates in each fibre. -/
def triangleFibres (a : Fan G z) : Labels G z hG a ⊕ Labels G z hG a → Outer G z :=
  Sum.elim (fiberVertex G z hG a)
    (fiberVertex G z hG (mate G z hG a) ∘ mateLabelEquiv G z hG a)

/-- The principal exterior Schur matrix on the two fibres of one fan pair. -/
def triangleFibreSchur (a : Fan G z) :
    Matrix (Labels G z hG a ⊕ Labels G z hG a) (Labels G z hG a ⊕ Labels G z hG a) K :=
  (exteriorSchur G z).submatrix (triangleFibres G z hG a) (triangleFibres G z hG a)

private theorem label_ne (a : Fan G z) (i : Labels G z hG a) : i.val ≠ a :=
  fun h => i.property (congrArg (fanGroup G z hG) h)

private theorem label_ne_mate (a : Fan G z) (i : Labels G z hG a) :
    i.val ≠ mate G z hG a :=
  fun h => i.property ((congrArg (fanGroup G z hG) h).trans (fanGroup_mate G z hG a))

private theorem fanIncidence_fiberVertex (a t : Fan G z) (j : Labels G z hG a) :
    fanIncidence G z t (fiberVertex G z hG a j) =
      (if t = a then 1 else 0) + (if t = j.val then 1 else 0) := by
  rw [fanIncidence_entry, labelsAt_fiberVertex]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hne := label_ne G z hG a j
  by_cases ha : t = a
  · subst t
    simp [hne.symm]
  · simp [ha]

private theorem fibreSchur_entry (a : Fan G z) (i j : Labels G z hG a) :
    exteriorSchur G z (fiberVertex G z hG a i) (fiberVertex G z hG a j) =
      -1 - (if (expectedFiberPairing G z hG a).partner i = j then 1 else 0) -
        (if (actualFiberPairing G z hG a).partner i = j then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    rw [exteriorSchur_apply_self G z hG]
    simp [(expectedFiberPairing G z hG a).ne_self i, (actualFiberPairing G z hG a).ne_self i]
  let u := fiberVertex G z hG a i
  let v := fiberVertex G z hG a j
  have huv : u.val ≠ v.val := fun h => hij (fiberVertex_injective G z hG a (Subtype.ext h))
  have hMate (t : Fan G z) := (fanPairing G hG z).ne_self t
  have hMateLabel : mate G z hG i.val ≠ a := by
    intro h
    exact label_ne_mate G z hG a i
      ((fanPairing G hG z).involutive i.val |>.symm.trans (congrArg (mate G z hG) h))
  have hI : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hExpected : mate G z hG i.val = j.val ↔ (expectedFiberPairing G z hG a).partner i = j :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hAdj : G.Adj u.val v.val ↔ (actualFiberPairing G z hG a).partner i = j :=
    (actualFiberPairing_eq_iff_adj G z hG a i j).symm
  change exteriorSchur G z u v = _
  rw [exteriorSchur_entry_of_labels G z hG u v a i.val (label_ne G z hG a i).symm
    (labelsAt_fiberVertex G z hG a i), gram_entry, if_neg huv]
  simp only [hAdj]
  simp only [v, fanIncidence_fiberVertex, if_true, if_neg (label_ne G z hG a j).symm,
    if_neg (label_ne G z hG a i), if_neg hI, if_neg (hMate a),
    if_neg (label_ne_mate G z hG a j).symm, if_neg hMateLabel, hExpected]
  split_ifs <;> decide

private theorem acrossFibreSchur_entry (a : Fan G z) (i j : Labels G z hG a) :
    exteriorSchur G z (triangleFibres G z hG a (Sum.inr i))
        (triangleFibres G z hG a (Sum.inl j)) =
      1 - 3 * (if i = j then 1 else 0) -
        (if (expectedFiberPairing G z hG a).partner i = j then 1 else 0) -
        (if (mateFiberPermutation G z hG a).symm i = j then 1 else 0) := by
  let u := fiberVertex G z hG a j
  let v := fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a i)
  have ha : a ≠ mate G z hG a := ((fanPairing G hG z).ne_self a).symm
  have hI (b : Labels G z hG a) : mate G z hG b.val ≠ a := by
    intro h
    exact label_ne_mate G z hG a b
      ((fanPairing G hG z).involutive b.val |>.symm.trans (congrArg (mate G z hG) h))
  have huv : u.val ≠ v.val := by
    intro h
    have hIn : a ∈ labelsAt G z v.val := by
      rw [← h, labelsAt_fiberVertex G z hG a j]
      simp
    rw [labelsAt_fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a i),
      Finset.mem_insert, Finset.mem_singleton] at hIn
    exact hIn.elim ha (label_ne G z hG a i).symm
  have hAdj : G.Adj v.val u.val ↔ (mateFiberPermutation G z hG a).symm i = j := by
    rw [G.adj_comm, ← mateFiberPermutation_eq_iff_adj G z hG a j i, Equiv.symm_apply_eq]
    exact eq_comm
  have hLabel : (mateLabelEquiv G z hG a i).val = i.val := rfl
  have hExpected : mate G z hG i.val = j.val ↔ (expectedFiberPairing G z hG a).partner i = j :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hSame : i.val = j.val ↔ i = j := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  change exteriorSchur G z v u = _
  rw [exteriorSchur_entry_of_labels G z hG v u (mate G z hG a) i.val
      (label_ne_mate G z hG a i).symm
      (by rw [labelsAt_fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a i), hLabel]),
    gram_entry, if_neg huv.symm]
  simp only [hAdj]
  simp only [u, fanIncidence_fiberVertex, if_true, if_neg ha.symm, if_neg (label_ne_mate G z hG a j).symm,
    if_neg (label_ne G z hG a i), if_neg (label_ne G z hG a j).symm, (fanPairing G hG z).involutive a,
    if_neg (hI i), hExpected, hSame]
  split_ifs <;> decide

private theorem fibreSchur_mulVec (a : Fan G z) (x : Labels G z hG a → K)
    (i : Labels G z hG a) : ((triangleFibreSchur G z hG a).submatrix Sum.inl Sum.inl *ᵥ x) i =
      -(∑ j, x j) - x ((expectedFiberPairing G z hG a).partner i) -
        x ((actualFiberPairing G z hG a).partner i) := by
  change (∑ j, exteriorSchur G z (fiberVertex G z hG a i) (fiberVertex G z hG a j) * x j) = _
  simp_rw [fibreSchur_entry G z hG a, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  simp

private theorem acrossFibreSchur_mulVec (a : Fan G z) (x : Labels G z hG a → K)
    (i : Labels G z hG a) : ((triangleFibreSchur G z hG a).submatrix Sum.inr Sum.inl *ᵥ x) i =
      (∑ j, x j) - 3 * x i - x ((expectedFiberPairing G z hG a).partner i) -
        x ((mateFiberPermutation G z hG a).symm i) := by
  change (∑ j, exteriorSchur G z (triangleFibres G z hG a (Sum.inr i))
    (triangleFibres G z hG a (Sum.inl j)) * x j) = _
  simp_rw [acrossFibreSchur_entry G z hG a, sub_mul, mul_assoc, ite_mul, one_mul,
    zero_mul, sum_sub_distrib]
  simp

/-- One fibre has rank eleven minus the nullity of its two matching
operators. The constant vector contributes the remaining kernel direction. -/
theorem fibreSchur_rank_add_matching_nullity (a : Fan G z) :
    ((triangleFibreSchur G z hG a).submatrix Sum.inl Sum.inl).rank +
      finrank K (matchingKernel (expectedFiberPairing G z hG a) (actualFiberPairing G z hG a)) =
      11 :=
  diagonal_rank_add_matching_nullity _ _ _ (fiberLabels_card G z hG a)
    (fibreSchur_mulVec G z hG a)

/-- After eliminating the fourteen fan vertices, the two fibres of
any triangle through the root still use at least eleven ranks. -/
theorem triangleFibreSchur_rank_ge (a : Fan G z) : 11 ≤ (triangleFibreSchur G z hG a).rank := by
  have hSymm : (triangleFibreSchur G z hG a)ᵀ = triangleFibreSchur G z hG a := by
    rw [triangleFibreSchur, transpose_submatrix, exteriorSchur_transpose]
  exact paired_block_rank_ge _ hSymm _ _ _ (fiberLabels_card G z hG a)
    (fibreSchur_mulVec G z hG a) (acrossFibreSchur_mulVec G z hG a)

/-- A restriction of the common exterior annihilated by the contacts
of a triangle's two fibres uses rank in addition to their principal block. -/
theorem fibre_and_orthogonal_exterior_rank_le (a : Fan G z)
    {S J : Type*} [Fintype S] [Fintype J] (g : S → Outer G z) (U : Matrix S J K)
    (hContact : ((exteriorSchur G z).submatrix (triangleFibres G z hG a) g) * U = 0) :
    14 + (triangleFibreSchur G z hG a).rank +
      (Uᵀ * ((exteriorSchur G z).submatrix g g * U)).rank ≤ (seidel G).rank := by
  classical
  let P := Labels G z hG a ⊕ Labels G z hG a
  let f := triangleFibres G z hG a
  let H := exteriorSchur G z
  let D := triangleFibreSchur G z hG a
  let C := H.submatrix f g
  let E := H.submatrix g g
  let B := H.submatrix (Sum.elim f g) (Sum.elim f g)
  let X : Matrix (P ⊕ S) (P ⊕ J) K := fromBlocks 1 0 0 U
  have hCT : Cᵀ = H.submatrix g f := by
    rw [show C = H.submatrix f g from rfl, transpose_submatrix, exteriorSchur_transpose]
  have hB : B = fromBlocks D C Cᵀ E := by
    rw [hCT]
    ext i j
    cases i <;> cases j <;> rfl
  have hCU : C * U = 0 := hContact
  have hUTC : Uᵀ * Cᵀ = 0 := by
    rw [← transpose_mul, hCU, transpose_zero]
  have hP : Xᵀ * (B * X) = fromBlocks D 0 0 (Uᵀ * (E * U)) := by
    simp [hB, X, fromBlocks_transpose, fromBlocks_multiply, hCU, hUTC]
  have hRank : D.rank + (Uᵀ * (E * U)).rank ≤ H.rank := calc
    _ = (Xᵀ * (B * X)).rank := by rw [hP, rank_block_diagonal]
    _ ≤ (B * X).rank := rank_mul_le_right _ _
    _ ≤ B.rank := rank_mul_le_left _ _
    _ ≤ H.rank := rank_submatrix_le _ _ _
  have hExterior := exteriorSchur_rank_add G z hG
  change H.rank + 14 = _ at hExterior
  change 14 + D.rank + (Uᵀ * (E * U)).rank ≤ _
  omega

/-- At rank thirty-six, the form on the common exterior of three
triangles has rank at most eleven on vectors orthogonal to one selected
triangle's two fibres, after eliminating the root's fan. -/
theorem three_triangles_contact_rank_le_eleven
    (i j k : Fin 7) {J : Type*} [Fintype J]
    (U : Matrix (↥(disjointExterior G z hG {i, j, k})) J K)
    (hContact : ((exteriorSchur G z).submatrix
      (triangleFibres G z hG (fanCoords G hG z (i, false)))
      (Subtype.val : ↥(disjointExterior G z hG {i, j, k}) → Outer G z)) * U = 0)
    (hRank : (seidel G).rank ≤ 36) :
    let S := disjointExterior G z hG {i, j, k}
    (Uᵀ * (exteriorSchurOn G z S S * U)).rank ≤ 11 := by
  dsimp only
  let a := fanCoords G hG z (i, false)
  let S := disjointExterior G z hG {i, j, k}
  have h := fibre_and_orthogonal_exterior_rank_le G z hG a Subtype.val U hContact
  have hFibre := triangleFibreSchur_rank_ge G z hG a
  change 14 + (triangleFibreSchur G z hG a).rank +
    (Uᵀ * (exteriorSchurOn G z S S * U)).rank ≤ _ at h
  change (Uᵀ * (exteriorSchurOn G z S S * U)).rank ≤ 11
  omega

/-- In the difference of rows with the same second label, the Schur
corrections cancel on every column avoiding the selected fan pair. -/
private theorem fibreSchur_difference (a : Fan G z) (b : Labels G z hG a)
    (x : Outer G z) (ha : a ∉ labelsAt G z x.val) (hm : mate G z hG a ∉ labelsAt G z x.val) :
    exteriorSchur G z (triangleFibres G z hG a (Sum.inl b)) x -
      exteriorSchur G z (triangleFibres G z hG a (Sum.inr b)) x =
    G.adjMatrix K (triangleFibres G z hG a (Sum.inr b)).val x.val -
      G.adjMatrix K (triangleFibres G z hG a (Sum.inl b)).val x.val := by
  let u := fiberVertex G z hG a b
  let v := fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a b)
  have hu : labelsAt G z u.val = {a, b.val} := labelsAt_fiberVertex G z hG a b
  have hv : labelsAt G z v.val = {mate G z hG a, b.val} :=
    labelsAt_fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a b)
  have huNe : u.val ≠ x.val := by
    intro h
    exact ha (by rw [← h, hu]; simp)
  have hvNe : v.val ≠ x.val := by
    intro h
    exact hm (by rw [← h, hv]; simp)
  have haZero : fanIncidence G z a x = 0 := by simp [fanIncidence_entry, ha]
  have hmZero : fanIncidence G z (mate G z hG a) x = 0 := by simp [fanIncidence_entry, hm]
  have hGram (w : Outer G z) (hw : w.val ≠ x.val) :
      gram G w.val x.val = 4 - G.adjMatrix K w.val x.val := by
    rw [gram_entry, if_neg hw]
    by_cases e : G.Adj w.val x.val
    · simp only [SimpleGraph.adjMatrix_apply, e, if_true]
      decide
    · simp [SimpleGraph.adjMatrix_apply, e]
  change exteriorSchur G z u x - exteriorSchur G z v x =
    G.adjMatrix K v.val x.val - G.adjMatrix K u.val x.val
  rw [exteriorSchur_entry_of_labels G z hG u x a b.val (label_ne G z hG a b).symm hu,
    exteriorSchur_entry_of_labels G z hG v x (mate G z hG a) b.val
      (label_ne_mate G z hG a b).symm hv,
    hGram u huNe, hGram v hvNe]
  simp only [(fanPairing G hG z).involutive a, haZero, hmZero]
  ring

/-- Each selected triangle contributes one row for each of its twelve
second labels. -/
abbrev FibreDifferenceRows (I : Finset (Fin 7)) :=
  Σ i : ↥I, Labels G z hG (fanCoords G hG z (i.val, false))

/-- The adjacency differences of same-label pairs from the selected
triangles, on the vertices outside all of them. -/
def fibreDifferenceExterior (I : Finset (Fin 7)) :
    Matrix (FibreDifferenceRows G z hG I) (↥(disjointExterior G z hG I)) K :=
  of fun u x =>
    let f := triangleFibres G z hG (fanCoords G hG z (u.1.val, false))
    G.adjMatrix K (f (Sum.inr u.2)).val x.val.val -
      G.adjMatrix K (f (Sum.inl u.2)).val x.val.val

private theorem label_not_mem_of_disjointExterior (I : Finset (Fin 7)) (a : Fan G z)
    (ha : fanGroup G z hG a ∈ I) (x : ↥(disjointExterior G z hG I)) :
    a ∉ labelsAt G z x.val.val := by
  intro hx
  have hApart : Disjoint (labelGroups G z hG x.val) I := (mem_filter.mp x.property).2
  exact Finset.disjoint_left.mp hApart (Finset.mem_image_of_mem _ hx) ha

private theorem fibreDifferenceExterior_factor (I : Finset (Fin 7)) :
    let S := disjointExterior G z hG I
    ∃ A : Matrix (FibreDifferenceRows G z hG I) (Outer G z) K,
      A * ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)) =
        fibreDifferenceExterior G z hG I := by
  classical
  dsimp only
  let S := disjointExterior G z hG I
  let H := exteriorSchur G z
  let A : Matrix (FibreDifferenceRows G z hG I) (Outer G z) K := of fun u x =>
    let f := triangleFibres G z hG (fanCoords G hG z (u.1.val, false))
    (if f (Sum.inl u.2) = x then 1 else 0) - (if f (Sum.inr u.2) = x then 1 else 0)
  refine ⟨A, ?_⟩
  ext u x
  let a := fanCoords G hG z (u.1.val, false)
  let f := triangleFibres G z hG a
  have hGroup : fanGroup G z hG a ∈ I := by
    change fanGroup G z hG (fanCoords G hG z (u.1.val, false)) ∈ I
    rw [fanGroup_coords]
    exact u.1.property
  have hMate : fanGroup G z hG (mate G z hG a) ∈ I := by rwa [fanGroup_mate]
  have hPick (w : Outer G z) :
      (∑ y, (if w = y then (1 : K) else 0) * H y x.val) = H w x.val := by
    simp_rw [ite_mul, one_mul, zero_mul]
    simp
  change (∑ y, ((if f (Sum.inl u.2) = y then 1 else 0) -
    (if f (Sum.inr u.2) = y then 1 else 0)) * H y x.val) = fibreDifferenceExterior G z hG I u x
  simp_rw [sub_mul, sum_sub_distrib, hPick]
  exact fibreSchur_difference G z hG a u.2 x.val
    (label_not_mem_of_disjointExterior G z hG I a hGroup x)
    (label_not_mem_of_disjointExterior G z hG I (mate G z hG a) hMate x)

private theorem fibreDifferenceExterior_rank_le_columns (I : Finset (Fin 7)) :
    let S := disjointExterior G z hG I
    (fibreDifferenceExterior G z hG I).rank ≤
      ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).rank := by
  dsimp only
  obtain ⟨A, hD⟩ := fibreDifferenceExterior_factor G z hG I
  rw [← hD]
  exact rank_mul_le_right _ _

/-- The stacked adjacency differences obey the symmetric rank budget
on the common support, with no Schur correction in their entries. -/
theorem fibreDifferenceExterior_rank_bound (I : Finset (Fin 7)) :
    let S := disjointExterior G z hG I
    14 + 2 * (fibreDifferenceExterior G z hG I).rank ≤
      (seidel G).rank + (exteriorSchurOn G z S S).rank := by
  dsimp only
  let S := disjointExterior G z hG I
  let f : S → Outer G z := Subtype.val
  have h := exteriorSchur_column_rank_bound G z hG f id
  have hFactor := fibreDifferenceExterior_rank_le_columns G z hG I
  change (fibreDifferenceExterior G z hG I).rank ≤ ((exteriorSchur G z).submatrix id f).rank
    at hFactor
  change 14 + 2 * ((exteriorSchur G z).submatrix id f).rank ≤
    (seidel G).rank + (exteriorSchurOn G z S S).rank at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hFactor) 14).trans h

/-- On the twenty-four shared columns there must be at least two
independent solutions of the thirty-six paired adjacency equations at rank 36. -/
theorem three_triangles_fibreDifference_nullity_ge_two (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hRank : (seidel G).rank ≤ 36) :
    2 ≤ finrank K (fibreDifferenceExterior G z hG {i, j, k}).mulVecLin.ker := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let D := fibreDifferenceExterior G z hG I
  have h := fibreDifferenceExterior_rank_le_columns G z hG I
  dsimp only at h
  have hCols := rank_submatrix_le (exteriorSchur G z) id (Subtype.val : S → Outer G z)
  have hExt := exteriorSchur_rank_add G z hG
  have hCount := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  change D.rank + finrank K D.mulVecLin.ker = finrank K (S → K) at hCount
  have hCard : S.card = 24 := by
    change (disjointExterior G z hG {i, j, k}).card = 24
    rw [card_disjointExterior_eq, card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]
    decide
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hCard] at hCount
  change D.rank ≤ ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).rank at h
  change 2 ≤ finrank K D.mulVecLin.ker
  omega

/-- If the adjacency differences already have rank 22 on a rank-36
candidate, they determine the full and principal Schur kernels on the
common exterior. -/
theorem fibreDifferenceExterior_kernel_eq_at_rank_limit (I : Finset (Fin 7))
    (hRank : (seidel G).rank ≤ 36)
    (hDiff : 22 ≤ (fibreDifferenceExterior G z hG I).rank) :
    let S := disjointExterior G z hG I
    (exteriorSchurOn G z S S).rank = 22 ∧
      (fibreDifferenceExterior G z hG I).mulVecLin.ker =
        ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker ∧
      (fibreDifferenceExterior G z hG I).mulVecLin.ker = (exteriorSchurOn G z S S).mulVecLin.ker := by
  dsimp only
  let S := disjointExterior G z hG I
  let f : S → Outer G z := Subtype.val
  let D := fibreDifferenceExterior G z hG I
  let B := (exteriorSchur G z).submatrix id f
  let E := exteriorSchurOn G z S S
  have h := fibreDifferenceExterior_rank_bound G z hG I
  change 14 + 2 * D.rank ≤ (seidel G).rank + E.rank at h
  have hExt := exteriorSchur_rank_add G z hG
  have hE := rank_submatrix_le (exteriorSchur G z) f f
  change E.rank ≤ (exteriorSchur G z).rank at hE
  change 22 ≤ D.rank at hDiff
  have hCore : E.rank = 22 := by omega
  have hB : B.rank ≤ (exteriorSchur G z).rank := rank_submatrix_le _ _ _
  have hD := fibreDifferenceExterior_rank_le_columns G z hG I
  change D.rank ≤ B.rank at hD
  have hRankEq : D.rank = B.rank := by omega
  have hKer : B.mulVecLin.ker ≤ D.mulVecLin.ker := by
    obtain ⟨A, hFactor⟩ := fibreDifferenceExterior_factor G z hG I
    change A * B = D at hFactor
    intro x hx
    apply LinearMap.mem_ker.mpr
    have hxZero : B *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    change D *ᵥ x = 0
    rw [← hFactor, ← mulVec_mulVec, hxZero, mulVec_zero]
  have hDimB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hDimD := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  change B.rank + finrank K B.mulVecLin.ker = finrank K (S → K) at hDimB
  change D.rank + finrank K D.mulVecLin.ker = finrank K (S → K) at hDimD
  rw [hRankEq] at hDimD
  have hDimEq := Nat.add_left_cancel (hDimB.trans hDimD.symm)
  have hKerEq : B.mulVecLin.ker = D.mulVecLin.ker :=
    Submodule.eq_of_le_of_finrank_le hKer hDimEq.ge
  have hBudget : (seidel G).rank ≤ 15 + ((exteriorSchur G z).submatrix f f).rank := by
    change (seidel G).rank ≤ 15 + E.rank
    omega
  have hPrincipal := exteriorSchur_principal_kernel_eq_columns G z hG f hBudget
  change E.mulVecLin.ker = B.mulVecLin.ker at hPrincipal
  exact ⟨hCore, hKerEq.symm, hKerEq.symm.trans hPrincipal.symm⟩

end Graph

end

end FloodAsymmetryAdjacentRoots

#print axioms FloodAsymmetryAdjacentRoots.fibreSchur_rank_add_matching_nullity
#print axioms FloodAsymmetryAdjacentRoots.triangleFibreSchur_rank_ge
#print axioms FloodAsymmetryAdjacentRoots.three_triangles_contact_rank_le_eleven
#print axioms FloodAsymmetryAdjacentRoots.fibreDifferenceExterior_rank_bound
#print axioms FloodAsymmetryAdjacentRoots.three_triangles_fibreDifference_nullity_ge_two
#print axioms FloodAsymmetryAdjacentRoots.fibreDifferenceExterior_kernel_eq_at_rank_limit
end
