/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import FloodAsymmetryOppositeGram
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

section

/-!
# Opposite responses for triples with a shared window

The opposite responses for distinct third fan pairs meet on only the
four vertices of the shared pair of groups. No nonzero vector in the
Schur image is supported there, so their dimensions add in the rank
budget of the shared window.
-/

namespace FloodAsymmetrySharedWindowResponses

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryWindowBalance FloodAsymmetryBalancedWindows
open FloodAsymmetryOppositeGram FloodAsymmetryOppositeCompletion FloodAsymmetryOppositeNorm
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem zeroExtend_restrict_eq {T : Type*} [DecidableEq T] (W : Finset T)
    (x : T → K) (hx : ∀ u ∉ W, x u = 0) :
    zeroExtend W (fun w : W => x w.val) = x := by
  funext u
  by_cases hu : u ∈ W
  · exact zeroExtend_apply_coe W _ ⟨u, hu⟩
  · rw [zeroExtend_apply_of_notMem _ _ hu, hx u hu]

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- A balanced isotropic vector on the four vertices of a pair of fan
groups must vanish. The label equations leave only a checkerboard. -/
theorem pairBlock_supported_schur_range_eq_zero (i j : Fin 7) (hij : i ≠ j)
    (x : Outer G z → K) (hx : x ∈ (exteriorSchur G z).mulVecLin.range)
    (hSupport : ∀ v ∉ block G z hG {i, j}, x v = 0) : x = 0 := by
  let W := block G z hG {i, j}
  let e := blockCoords G z hG i j hij
  let f (p : Bool × Bool) := x (e p).val
  have hExtend : zeroExtend W (fun w : W => x w.val) = x :=
    zeroExtend_restrict_eq W x hSupport
  obtain ⟨y, rfl⟩ := hx
  change zeroExtend W (fun w : W => (exteriorSchur G z *ᵥ y) w.val) = exteriorSchur G z *ᵥ y
    at hExtend
  have hBalanced : fanIncidence G z *ᵥ (exteriorSchur G z *ᵥ y) = 0 := by
    rw [mulVec_mulVec, fanIncidence_mul_exteriorSchur G z hG, zero_mulVec]
  have hIsotropic : (exteriorSchur G z *ᵥ y) ⬝ᵥ (exteriorSchur G z *ᵥ y) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, exteriorSchur_transpose,
      mulVec_mulVec, exteriorSchur_mul_self G z hG, zero_mulVec, zero_dotProduct]
  have hLabel (l : Fan G z) :
      ∑ p : Bool × Bool, fanIncidence G z l (e p).val * f p = 0 := by
    have hl := congrFun hBalanced l
    rw [← hExtend, mulVec_zeroExtend] at hl
    change (∑ w : W, fanIncidence G z l w.val * (exteriorSchur G z *ᵥ y) w.val) = 0 at hl
    rw [← Equiv.sum_comp e] at hl
    exact hl
  have hRow (b : Bool) : f (b, false) + f (b, true) = 0 := by
    have h := hLabel (fanCoords G hG z (i, b))
    cases b <;>
      simpa [e, fanIncidence_entry, labelsAt_blockCoords, hij,
        (fanCoords G hG z).injective.eq_iff, Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using h
  have hCol : f (false, false) + f (true, false) = 0 := by
    have h := hLabel (fanCoords G hG z (j, false))
    simpa [e, fanIncidence_entry, labelsAt_blockCoords, hij.symm,
      (fanCoords G hG z).injective.eq_iff, Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using h
  have hNorm : ∑ p : Bool × Bool, f p * f p = 0 := by
    calc
      _ = ∑ w : W, (exteriorSchur G z *ᵥ y) w.val * (exteriorSchur G z *ᵥ y) w.val :=
        Equiv.sum_comp e _
      _ = (exteriorSchur G z *ᵥ y) ⬝ᵥ (exteriorSchur G z *ᵥ y) := by
        rw [Finset.sum_coe_sort W (fun w => (exteriorSchur G z *ᵥ y) w * (exteriorSchur G z *ᵥ y) w),
          dotProduct]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro w _ hw
        have hz : (exteriorSchur G z *ᵥ y) w = 0 := hSupport w hw
        rw [hz, zero_mul]
      _ = 0 := hIsotropic
  have h01 : f (false, true) = -f (false, false) := by linear_combination hRow false
  have h10 : f (true, false) = -f (false, false) := by linear_combination hCol
  have h11 : f (true, true) = f (false, false) := by linear_combination hRow true - hCol
  have hFour : (4 : K) * (f (false, false)) ^ 2 = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, h01, h10, h11, neg_mul_neg] at hNorm
    linear_combination hNorm
  have h00 : f (false, false) = 0 := by
    simpa only [pow_two, mul_self_eq_zero] using (mul_eq_zero.mp hFour).resolve_left (by decide)
  have hAll (p : Bool × Bool) : f p = 0 := by
    obtain ⟨u, v⟩ := p
    cases u <;> cases v <;> simp [h00, h01, h10, h11]
  funext w
  by_cases hw : w ∈ W
  · obtain ⟨p, hp⟩ := e.surjective ⟨w, hw⟩
    exact (congrArg (fun q : W => (exteriorSchur G z *ᵥ y) q.val) hp).symm.trans (hAll p)
  · exact hSupport w hw

/-- The five choices of a third fan group for a fixed pair of groups. -/
abbrev ThirdGroups (i j : Fin 7) := ↥((univ : Finset (Fin 7)) \ {i, j})

/-- Opposite adjacency restricted to the common kernel of a triple. -/
abbrev oppositeOnCorrectedKernel (i j k : Fin 7) :=
  (oppositeAdjacency G hG z {i, j, k}).mulVecLin.domRestrict
    (threeCorrectedWindows G hG z i j k).mulVecLin.ker

private def zeroExtendLinear {T : Type*} [DecidableEq T] (W : Finset T) :
    (↥W → K) →ₗ[K] (T → K) where
  toFun := zeroExtend W
  map_add' x y := by
    simp only [zeroExtend, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a x := by
    simp only [zeroExtend, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul]

private def exteriorOnly {O P : Type*} : (O → K) →ₗ[K] (O ⊕ P → K) where
  toFun u := Sum.elim u 0
  map_add' u v := by
    funext p
    cases p <;> simp
  map_smul' a u := by
    funext p
    cases p <;> simp

private theorem third_group_ne_left {i j : Fin 7} (k : ThirdGroups i j) : k.val ≠ i :=
  fun h => (Finset.mem_sdiff.mp k.property).2 (by simp [h])

private theorem third_group_ne_right {i j : Fin 7} (k : ThirdGroups i j) : k.val ≠ j :=
  fun h => (Finset.mem_sdiff.mp k.property).2 (by simp [h])

private theorem mem_block_of_mem_two_opposites {i j : Fin 7} (hij : i ≠ j)
    {k l : ThirdGroups i j} (hkl : k ≠ l) {w : Outer G z}
    (hk : w ∈ oppositeRows G hG z {i, j, k.val}) (hl : w ∈ oppositeRows G hG z {i, j, l.val}) :
    w ∈ block G z hG {i, j} := by
  rw [mem_block]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have hka := groups_subset_of_mem_opposite G hG z {i, j, k.val} hk ha
    have hla := groups_subset_of_mem_opposite G hG z {i, j, l.val} hl ha
    simp only [mem_insert, mem_singleton] at hka hla ⊢
    rcases hka with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · rcases hla with hi | hj | he'
      · exact Or.inl hi
      · exact Or.inr hj
      · exact (hkl (Subtype.ext (he.symm.trans he'))).elim
  · rw [card_pair hij, card_labelGroups]

/-- On the common corrected kernel the Schur response is exactly the
negative opposite adjacency, extended by zero. -/
theorem schur_response_of_corrected_kernel (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ x = 0) :
    exteriorSchur G z *ᵥ zeroExtend (disjointExterior G z hG {i, j, k}) x =
      zeroExtend (oppositeRows G hG z {i, j, k}) (-(oppositeAdjacency G hG z {i, j, k} *ᵥ x)) := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := oppositeRows G hG z I
  have hC : x ∈ (threeCorrectedWindows G hG z i j k).mulVecLin.ker := LinearMap.mem_ker.mpr hx
  rw [threeCorrectedWindows_kernel_eq G hG z i j k hij hik hjk] at hC
  have hW : x ∈ threeWindowKernel G hG z i j k := hC.1
  have hSupp := three_triangle_schur_supported_opposite G hG z i j k hij hik hjk x
    (LinearMap.mem_ker.mp hW.1.1) (LinearMap.mem_ker.mp hW.1.2) (LinearMap.mem_ker.mp hW.2)
  have hBal := threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x hx
  have hCompare := correctedExterior_mulVec_of_balanced G z hG (zeroExtend S x) hBal
  rw [mulVec_zeroExtend, mulVec_zeroExtend] at hCompare
  have hQ : correctedExteriorOn G z Q S *ᵥ x = exteriorSchurOn G z Q S *ᵥ x :=
    funext fun w => congrFun hCompare w.val
  change exteriorSchur G z *ᵥ zeroExtend S x =
    zeroExtend Q ((Matrix.of fun v w => (2 : K) - G.adjMatrix K v.val.val w.val.val) *ᵥ x) at hSupp
  rw [← exteriorSchurOn_opposite G hG z I, ← hQ, correctedOpposite_mulVec_of_balanced G hG z I x hBal]
    at hSupp
  exact hSupp

private theorem extended_opposite_mem_ranges (i j : Fin 7) (hij : i ≠ j) (k : ThirdGroups i j)
    (y : ↥(oppositeRows G hG z {i, j, k.val}) → K)
    (hy : y ∈ (oppositeOnCorrectedKernel G hG z i j k.val).range) :
    let I := (univ : Finset (Fin 7)) \ {i, j}
    let Q := oppositeRows G hG z {i, j, k.val}
    let E := (windowExtensionEquations G hG z I).mulVecLin.domRestrict
      (windowMatrix G hG z I).mulVecLin.ker
    let u := -(zeroExtend Q y)
    u ∈ (exteriorSchur G z).mulVecLin.range ∧ exteriorOnly (P := I × Bool) u ∈ E.range := by
  dsimp only
  let I := (univ : Finset (Fin 7)) \ {i, j}
  let W := windowExterior G hG z I
  let S := disjointExterior G z hG {i, j, k.val}
  let Q := oppositeRows G hG z {i, j, k.val}
  have hijW : W = disjointExterior G z hG {i, j} := by
    change disjointExterior G z hG (univ \ I) = _
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ ({i, j} : Finset (Fin 7)))]
  have hSW : S ⊆ W := by
    rw [hijW]
    intro u hu
    refine Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hu).2.mono_right ?_⟩
    simp [Finset.insert_subset_iff]
  obtain ⟨x, hxValue⟩ := hy
  let X := zeroExtend S x.val
  let xW : W → K := fun w => X w.val
  have hx : threeCorrectedWindows G hG z i j k.val *ᵥ x.val = 0 :=
    LinearMap.mem_ker.mp x.property
  have hValue : oppositeAdjacency G hG z {i, j, k.val} *ᵥ x.val = y := hxValue
  have hBal := threeCorrectedWindows_kernel_balanced G hG z i j k.val hij
    (third_group_ne_left k).symm (third_group_ne_right k).symm x.val hx
  have hResponse := schur_response_of_corrected_kernel G hG z i j k.val hij
    (third_group_ne_left k).symm (third_group_ne_right k).symm x.val hx
  rw [hValue] at hResponse
  have hFull : exteriorSchur G z *ᵥ X = -(zeroExtend Q y) :=
    hResponse.trans (map_neg (zeroExtendLinear Q) y)
  refine ⟨⟨X, hFull⟩, ?_⟩
  have hExtend : zeroExtend W xW = X :=
    zeroExtend_restrict_eq W X (fun u hu => zeroExtend_apply_of_notMem S x.val (fun h => hu (hSW h)))
  have hFirst : correctedExteriorOn G z (disjointExterior G z hG {i, j}) S *ᵥ x.val = 0 := by
    simp only [threeCorrectedWindows, fromRows_mulVec_zero_iff] at hx
    exact hx.1
  have hWindow : windowMatrix G hG z I *ᵥ xW = 0 := by
    rw [windowMatrix_eq_correctedExteriorOn G hG z I]
    funext w
    have hAt := congrFun (mulVec_zeroExtend (correctedExterior G z) W xW) w.val
    change (correctedExterior G z *ᵥ zeroExtend W xW) w.val =
      (correctedExteriorOn G z W W *ᵥ xW) w at hAt
    rw [← hAt, hExtend, mulVec_zeroExtend]
    exact congrFun hFirst (⟨w.val, hijW ▸ w.property⟩ : ↥(disjointExterior G z hG {i, j}))
  have hInc : windowIncidence G hG z I *ᵥ xW = 0 := by
    change fanIncidence G z *ᵥ X = 0 at hBal
    rw [← hExtend, mulVec_zeroExtend] at hBal
    funext a
    exact congrFun hBal (selectedLabel G hG z I a)
  have hLabels : windowLabelEquations G hG z I *ᵥ xW = 0 := by
    rw [windowLabelEquations, ← mulVec_mulVec, hInc, mulVec_zero]
  refine ⟨⟨xW, LinearMap.mem_ker.mpr hWindow⟩, ?_⟩
  change windowExtensionEquations G hG z I *ᵥ xW = exteriorOnly (P := I × Bool) (-(zeroExtend Q y))
  rw [windowExtensionEquations, fromRows_mulVec, hLabels, ← mulVec_zeroExtend, hExtend, hFull]
  rfl

set_option maxHeartbeats 2000000 in
/-- The opposite responses for every third group and the label equations
spend disjoint parts of the extension rank of their common window. -/
theorem sharedWindow_label_and_opposite_rank_budget (i j : Fin 7) (hij : i ≠ j) :
    let I := (univ : Finset (Fin 7)) \ {i, j}
    let L := (windowLabelEquations G hG z I).mulVecLin.domRestrict
      (windowMatrix G hG z I).mulVecLin.ker
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    5 + t + 2 * (finrank K L.range +
      ∑ k : ThirdGroups i j, finrank K (oppositeOnCorrectedKernel G hG z i j k.val).range) ≤
      (seidel G).rank := by
  classical
  dsimp only
  let O := Outer G z
  let I := (univ : Finset (Fin 7)) \ {i, j}
  let H := windowMatrix G hG z I
  let L := (windowLabelEquations G hG z I).mulVecLin.domRestrict H.mulVecLin.ker
  let E := (windowExtensionEquations G hG z I).mulVecLin.domRestrict H.mulVecLin.ker
  let Q (k : ThirdGroups i j) := oppositeRows G hG z {i, j, k.val}
  let R (k : ThirdGroups i j) := (oppositeOnCorrectedKernel G hG z i j k.val).range
  let P := (k : ThirdGroups i j) → R k
  let lift (k : ThirdGroups i j) : R k →ₗ[K] (O → K) :=
    (-zeroExtendLinear (Q k)).comp (R k).subtype
  let f : P →ₗ[K] (O → K) := ∑ k, (lift k).comp (LinearMap.proj k)
  have hLift (k : ThirdGroups i j) (x : R k) :
      lift k x ∈ (exteriorSchur G z).mulVecLin.range ∧
        exteriorOnly (P := I × Bool) (lift k x) ∈ E.range :=
    extended_opposite_mem_ranges G hG z i j hij k x.val x.property
  have hf (x : P) : f x = ∑ k, lift k (x k) := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hInjective : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro x hx
    have hZero : f x = 0 := LinearMap.mem_ker.mp hx
    suffices x = 0 by simp [this]
    funext k
    have hOutside (l : ThirdGroups i j) (u : O) (hu : u ∉ Q l) : lift l (x l) u = 0 := by
      change (-(zeroExtend (Q l) (x l).val)) u = 0
      rw [Pi.neg_apply, zeroExtend_apply_of_notMem _ _ hu, neg_zero]
    have hSupport : ∀ u ∉ block G z hG {i, j}, lift k (x k) u = 0 := by
      intro u hu
      by_cases hk : u ∈ Q k
      · have hs := congrFun hZero u
        rw [hf, Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single k] at hs
        · exact hs
        · intro l _ hl
          exact hOutside l u (fun hq => hu (mem_block_of_mem_two_opposites G hG z hij hl hq hk))
        · intro h
          exact (h (mem_univ _)).elim
      · exact hOutside k u hk
    have h := pairBlock_supported_schur_range_eq_zero G hG z i j hij _ (hLift k (x k)).1 hSupport
    apply Subtype.ext
    funext q
    change (x k).val q = 0
    change (-(zeroExtend (Q k) (x k).val)) = 0 at h
    simpa only [Pi.neg_apply, zeroExtend_apply_coe, Pi.zero_apply, neg_eq_zero] using congrFun h q.val
  have hfE (x : P) : exteriorOnly (P := I × Bool) (f x) ∈ E.range := by
    rw [hf, map_sum]
    exact E.range.sum_mem (fun k _ => (hLift k (x k)).2)
  let p := LinearMap.funLeft K K (Sum.inr : (I × Bool) → O ⊕ (I × Bool))
  let pE := p.domRestrict E.range
  have hComp : p.comp E = L := by
    ext x a
    change (windowExtensionEquations G hG z I *ᵥ x.val) (Sum.inr a) =
      (windowLabelEquations G hG z I *ᵥ x.val) a
    rw [windowExtensionEquations, fromRows_mulVec]
    rfl
  have hRange : pE.range = L.range := by
    rw [← hComp, LinearMap.range_comp]
    exact LinearMap.range_domRestrict _ _
  let fE := ((exteriorOnly (P := I × Bool)).comp f).codRestrict E.range hfE
  let fKer := fE.codRestrict pE.ker (fun x => LinearMap.mem_ker.mpr (by funext a; rfl))
  have hInj : Function.Injective fKer := by
    intro x y he
    apply hInjective
    funext u
    exact congrArg (fun w : pE.ker => w.val.val (Sum.inl u)) he
  have hDim := LinearMap.finrank_le_finrank_of_injective hInj
  change finrank K P ≤ finrank K pE.ker at hDim
  rw [Module.finrank_pi_fintype] at hDim
  have hRank := LinearMap.finrank_range_add_finrank_ker pE
  rw [hRange] at hRank
  have hTotal : finrank K L.range + (∑ k : ThirdGroups i j, finrank K (R k)) ≤ finrank K E.range :=
    (Nat.add_le_add_left hDim _).trans_eq hRank
  have hFive : I.card = 5 := FloodAsymmetryWindowBalance.card_compl_fanPair hij
  have hBudget := windowExtension_rank_budget G hG z I hFive
  change 5 + H.rank + 2 * finrank K E.range ≤ (seidel G).rank at hBudget
  rw [show H.rank = (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank from
    windowMatrix_rank_twoFanTriangles G hG z i j hij] at hBudget
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hTotal) _).trans hBudget

/-- The label contribution is computed by adding just the label rows
to the principal window. -/
theorem window_label_rank_add_window_rank (I : Finset (Fin 7)) :
    let H := windowMatrix G hG z I
    let B := windowLabelEquations G hG z I
    H.rank + finrank K (B.mulVecLin.domRestrict H.mulVecLin.ker).range =
      (fromRows H B).rank := by
  intro H B
  apply rank_add_restricted_range_eq
  ext x
  exact fromRows_mulVec_zero_iff H B x

/-- The total number of independent opposite and label conditions
available in the rank-36 case. -/
theorem sharedWindow_label_and_opposite_rank_le_of_rank_le_36 (i j : Fin 7) (hij : i ≠ j)
    (hRank : (seidel G).rank ≤ 36) :
    let I := (univ : Finset (Fin 7)) \ {i, j}
    let L := (windowLabelEquations G hG z I).mulVecLin.domRestrict
      (windowMatrix G hG z I).mulVecLin.ker
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    finrank K L.range +
      (∑ k : ThirdGroups i j, finrank K (oppositeOnCorrectedKernel G hG z i j k.val).range) ≤
      (31 - t) / 2 := by
  have h := sharedWindow_label_and_opposite_rank_budget G hG z i j hij
  dsimp only at h ⊢
  omega

/-- A short integral response certified by the common columns and
the recovered opposite Gram and label counts. -/
def HasShortOppositeResponse (i j k : Fin 7) : Prop :=
  ∃ x : ↥(disjointExterior G z hG {i, j, k}) → ℤ,
    threeCorrectedWindows G hG z i j k *ᵥ (fun w => (x w : K)) = 0 ∧
      oppositeMarginsOverFromTwoWindows G hG z ℤ i j k *ᵥ x = 0 ∧
      0 < oppositeNormFromTwoWindows G hG z i j k x ∧
      oppositeNormFromTwoWindows G hG z i j k x < 196

private theorem opposite_rank_pos_of_short_response (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : HasShortOppositeResponse G hG z i j k) :
    1 ≤ finrank K (oppositeOnCorrectedKernel G hG z i j k).range := by
  obtain ⟨x, hC, hLab, hPos, hShort⟩ := hx
  let F := oppositeOnCorrectedKernel G hG z i j k
  let w : (threeCorrectedWindows G hG z i j k).mulVecLin.ker :=
    ⟨fun v => (x v : K), LinearMap.mem_ker.mpr hC⟩
  have hw : F w ≠ 0 :=
    oppositeAdjacency_mulVec_ne_zero_of_short_norm G hG z i j k hij hik hjk x hLab hPos hShort
  apply Submodule.one_le_finrank_iff.mpr
  intro he
  have hm := LinearMap.mem_range_self F w
  rw [show F.range = ⊥ from he] at hm
  exact hw (by simpa using hm)

/-- Each third group with a short response contributes at least one rank
in addition to the label contribution and the other short responses. -/
theorem sharedWindow_short_responses_rank_budget (i j : Fin 7) (hij : i ≠ j)
    (S : Finset (ThirdGroups i j))
    (hS : ∀ k ∈ S, HasShortOppositeResponse G hG z i j k.val) :
    let I := (univ : Finset (Fin 7)) \ {i, j}
    let L := (windowLabelEquations G hG z I).mulVecLin.domRestrict
      (windowMatrix G hG z I).mulVecLin.ker
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    5 + t + 2 * (finrank K L.range + S.card) ≤ (seidel G).rank := by
  let q (k : ThirdGroups i j) := finrank K (oppositeOnCorrectedKernel G hG z i j k.val).range
  have hCount : S.card ≤ ∑ k : ThirdGroups i j, q k := by
    calc
      _ = ∑ _k ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ k ∈ S, q k := Finset.sum_le_sum (fun k hk =>
        opposite_rank_pos_of_short_response G hG z i j k.val hij
          (third_group_ne_left k).symm (third_group_ne_right k).symm (hS k hk))
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hBudget := sharedWindow_label_and_opposite_rank_budget G hG z i j hij
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hCount _)) _).trans hBudget

theorem seidel_rank_ge_37_of_sharedWindow_short_responses (i j : Fin 7) (hij : i ≠ j)
    (S : Finset (ThirdGroups i j))
    (hS : ∀ k ∈ S, HasShortOppositeResponse G hG z i j k.val)
    (hEnough : 32 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank + 2 * S.card) :
    37 ≤ (seidel G).rank := by
  have h := sharedWindow_short_responses_rank_budget G hG z i j hij S hS
  dsimp only at h
  omega

end

end FloodAsymmetrySharedWindowResponses

end

section

/-!
# The label ranks of overlapping windows

The ranks can be separated by restricting the Schur map to the label
kernel. Differences between mate labels provide rank certificates from
proper common exteriors of a window.
-/

namespace FloodAsymmetryWindowLabelRanks

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryWindowBalance FloodAsymmetryBalancedWindows
open FloodAsymmetrySharedWindowResponses
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem rank_split_at_two_kernels {S L R : Type*} [Fintype S] (H : Matrix S S K)
    (A : Matrix R S K) (B : Matrix L S K)
    (hKernel : (fromRows A B).mulVecLin.ker ≤ H.mulVecLin.ker) :
    H.rank + finrank K ((fromRows A B).mulVecLin.domRestrict H.mulVecLin.ker).range =
      B.rank + finrank K (A.mulVecLin.domRestrict B.mulVecLin.ker).range := by
  let C := fromRows A B
  have hHB : C.mulVecLin.ker = H.mulVecLin.ker ⊓ C.mulVecLin.ker :=
    (inf_eq_right.mpr hKernel).symm
  have hBA : C.mulVecLin.ker = B.mulVecLin.ker ⊓ A.mulVecLin.ker := by
    ext x
    exact (fromRows_mulVec_zero_iff A B x).trans and_comm
  exact (rank_add_restricted_range_eq H C C hHB).trans
    (rank_add_restricted_range_eq B A C hBA).symm

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

private theorem principal_extension_ker_le_window (I : Finset (Fin 7)) :
    let W := windowExterior G hG z I
    let E := exteriorSchurOn G z W W
    let L := windowLabelEquations G hG z I
    (fromRows E L).mulVecLin.ker ≤ (windowMatrix G hG z I).mulVecLin.ker := by
  intro W E L x hx
  have h := (fromRows_mulVec_zero_iff E L x).mp (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  change windowMatrix G hG z I *ᵥ x = 0
  rw [windowMatrix_eq_schur_add_correction G hG z I, add_mulVec,
    windowLabelCorrection, ← mulVec_mulVec, h.1, h.2, mulVec_zero, zero_add]

private theorem full_extension_ker_le_window (I : Finset (Fin 7)) :
    (windowExtensionEquations G hG z I).mulVecLin.ker ≤
      (windowMatrix G hG z I).mulVecLin.ker := by
  let W := windowExterior G hG z I
  let N := (exteriorSchur G z).submatrix id (Subtype.val : W → Outer G z)
  let E := exteriorSchurOn G z W W
  let L := windowLabelEquations G hG z I
  intro x hx
  have h := (fromRows_mulVec_zero_iff N L x).mp (LinearMap.mem_ker.mp hx)
  apply principal_extension_ker_le_window G hG z I
  exact LinearMap.mem_ker.mpr ((fromRows_mulVec_zero_iff E L x).mpr
    ⟨funext fun w => congrFun h.1 w.val, h.2⟩)

/-- The two ways of paying for extensions of a window. The rank of
the label kernel's Schur image, plus nine, equals the window rank
plus its extension rank. This holds on the principal rows and on
all exterior rows. -/
theorem window_label_rank_split (I : Finset (Fin 7)) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let H := windowMatrix G hG z I
    let L := windowLabelEquations G hG z I
    let E := exteriorSchurOn G z W W
    let N := (exteriorSchur G z).submatrix id (Subtype.val : W → Outer G z)
    H.rank + finrank K ((fromRows E L).mulVecLin.domRestrict H.mulVecLin.ker).range =
      9 + finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range ∧
    H.rank + finrank K ((windowExtensionEquations G hG z I).mulVecLin.domRestrict H.mulVecLin.ker).range =
      9 + finrank K (N.mulVecLin.domRestrict L.mulVecLin.ker).range := by
  dsimp only
  have hL := windowLabelEquations_rank G hG z I hI
  constructor
  · have h := rank_split_at_two_kernels _ _ _ (principal_extension_ker_le_window G hG z I)
    rwa [hL] at h
  · have h := rank_split_at_two_kernels (windowMatrix G hG z I)
      ((exteriorSchur G z).submatrix id (Subtype.val : windowExterior G hG z I → Outer G z))
      (windowLabelEquations G hG z I) (full_extension_ker_le_window G hG z I)
    rwa [hL] at h

/-- A certificate from Schur columns whose coefficients already
satisfy the label equations of the window. -/
theorem seidel_add_window_rank_ge_label_kernel_rank (I : Finset (Fin 7)) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let L := windowLabelEquations G hG z I
    let N := (exteriorSchur G z).submatrix id (Subtype.val : W → Outer G z)
    23 + 2 * finrank K (N.mulVecLin.domRestrict L.mulVecLin.ker).range ≤
      (seidel G).rank + (windowMatrix G hG z I).rank := by
  have h := (window_label_rank_split G hG z I hI).2
  have hBudget := windowExtension_rank_budget G hG z I hI
  dsimp only at hBudget ⊢
  omega

/-- The principal Schur images on the label kernel alone can exclude
rank 36, with every opposite response allowed to vanish. -/
theorem seidel_add_window_rank_ge_principal_label_kernel_rank (I : Finset (Fin 7))
    (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let L := windowLabelEquations G hG z I
    let E := exteriorSchurOn G z W W
    23 + 2 * finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range ≤
      (seidel G).rank + (windowMatrix G hG z I).rank := by
  intro W L E
  let N := (exteriorSchur G z).submatrix id (Subtype.val : W → Outer G z)
  let p := LinearMap.funLeft K K (Subtype.val : W → Outer G z)
  have hComp : E.mulVecLin.domRestrict L.mulVecLin.ker =
      p.comp (N.mulVecLin.domRestrict L.mulVecLin.ker) := rfl
  have hLe : finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range ≤
      finrank K (N.mulVecLin.domRestrict L.mulVecLin.ker).range := by
    rw [hComp, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hLe) _).trans
    (seidel_add_window_rank_ge_label_kernel_rank G hG z I hI)

private theorem principal_extension_rank_eq_label (I : Finset (Fin 7)) :
    let W := windowExterior G hG z I
    let H := windowMatrix G hG z I
    let L := windowLabelEquations G hG z I
    let E := exteriorSchurOn G z W W
    finrank K ((fromRows E L).mulVecLin.domRestrict H.mulVecLin.ker).range =
      finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range := by
  intro W H L E
  let B := windowIncidence G hG z I
  let C := (fromRows E L).mulVecLin.domRestrict H.mulVecLin.ker
  let A := L.mulVecLin.domRestrict H.mulVecLin.ker
  let p : ((↥I × Bool) → K) →ₗ[K] ((↥W ⊕ (↥I × Bool)) → K) :=
    LinearMap.pi (fun u => match u with
      | .inl w => -(LinearMap.proj w).comp Bᵀ.mulVecLin
      | .inr a => LinearMap.proj a)
  have hInj : Function.Injective p := by
    intro x y h
    funext a
    exact congrFun h (Sum.inr a)
  have hComp : C = p.comp A := by
    ext x u
    have hx : H *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    have hMatrix := congrArg (fun M : Matrix (↥W) (↥W) K => M *ᵥ x.val)
      (windowMatrix_eq_schur_add_correction G hG z I)
    have hSum : (E + windowLabelCorrection G hG z I) *ᵥ x.val = 0 := hMatrix.symm.trans hx
    rw [add_mulVec, windowLabelCorrection, ← mulVec_mulVec] at hSum
    have hE : E *ᵥ x.val = -(Bᵀ *ᵥ (L *ᵥ x.val)) := add_eq_zero_iff_eq_neg.mp hSum
    change (fromRows E L *ᵥ x.val) u = p (L *ᵥ x.val) u
    rw [fromRows_mulVec, hE]
    cases u <;> rfl
  change finrank K C.range = finrank K A.range
  rw [hComp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hInj A.range).finrank_eq.symm

/-- The label equations on the window kernel have exactly the rank
left over after measuring the principal Schur images on the label kernel. -/
theorem window_rank_add_label_rank_eq (I : Finset (Fin 7)) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let H := windowMatrix G hG z I
    let L := windowLabelEquations G hG z I
    let E := exteriorSchurOn G z W W
    H.rank + finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range =
      9 + finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range := by
  have h := (window_label_rank_split G hG z I hI).1
  dsimp only at h ⊢
  rwa [principal_extension_rank_eq_label G hG z I] at h

/-- The opposite ranks charge the same budget in the formulation
using the principal Schur images on the label kernel. -/
theorem sharedWindow_principal_label_kernel_and_opposite_rank_budget (i j : Fin 7)
    (hij : i ≠ j) :
    let I := (univ : Finset (Fin 7)) \ {i, j}
    let W := windowExterior G hG z I
    let H := windowMatrix G hG z I
    let L := windowLabelEquations G hG z I
    let E := exteriorSchurOn G z W W
    23 + 2 * (finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range +
      ∑ k : ThirdGroups i j, finrank K (oppositeOnCorrectedKernel G hG z i j k.val).range) ≤
        (seidel G).rank + H.rank := by
  intro I W H L E
  let e := finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range
  let s := finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range
  let q := ∑ k : ThirdGroups i j, finrank K (oppositeOnCorrectedKernel G hG z i j k.val).range
  have hFive : I.card = 5 := FloodAsymmetryWindowBalance.card_compl_fanPair hij
  have h : H.rank + e = 9 + s := window_rank_add_label_rank_eq G hG z I hFive
  have hBudget := sharedWindow_label_and_opposite_rank_budget G hG z i j hij
  dsimp only at hBudget
  rw [← windowMatrix_rank_twoFanTriangles G hG z i j hij] at hBudget
  change 5 + H.rank + 2 * (e + q) ≤ (seidel G).rank at hBudget
  change 23 + 2 * (s + q) ≤ (seidel G).rank + H.rank
  omega

/-- Comparing the two signs of the incident labels for each fan pair. -/
def windowMateDifferences (I : Finset (Fin 7)) :
    Matrix (↥I) (↥(windowExterior G hG z I)) K :=
  of fun a w => windowIncidence G hG z I (a, false) w - windowIncidence G hG z I (a, true) w

theorem windowMateDifferences_mulVec (I : Finset (Fin 7)) (x : windowExterior G hG z I → K)
    (a : I) :
    (windowMateDifferences G hG z I *ᵥ x) a =
      (windowIncidence G hG z I *ᵥ x) (a, false) - (windowIncidence G hG z I *ᵥ x) (a, true) := by
  simp only [windowMateDifferences, mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib]

/-- A vector on the proper common exterior avoiding group a has zero
label difference for that group. -/
theorem windowMateDifferences_zero_of_avoids (I : Finset (Fin 7))
    (x : windowExterior G hG z I → K) (a : I)
    (hAvoid : ∀ w : windowExterior G hG z I, a.val ∈ labelGroups G z hG w.val → x w = 0) :
    (windowMateDifferences G hG z I *ᵥ x) a = 0 := by
  rw [windowMateDifferences_mulVec]
  have hZero (b : Bool) : (windowIncidence G hG z I *ᵥ x) (a, b) = 0 := by
    change (∑ w : windowExterior G hG z I,
      fanIncidence G z (selectedLabel G hG z I (a, b)) w.val * x w) = 0
    apply Finset.sum_eq_zero
    intro w _
    rw [fanIncidence_entry]
    split_ifs with h
    · have hm : a.val ∈ labelGroups G z hG w.val := by
        rw [← fanGroup_selectedLabel G hG z I (a, b)]
        exact Finset.mem_image_of_mem _ h
      rw [hAvoid _ hm, mul_zero]
    · exact zero_mul _
  rw [hZero false, hZero true, sub_zero]

/-- Differences between mates use only part of the rank charged to
the label equations. -/
theorem window_mate_difference_rank_le_label_rank (I : Finset (Fin 7)) :
    let H := windowMatrix G hG z I
    let D := windowMateDifferences G hG z I
    let L := windowLabelEquations G hG z I
    finrank K (D.mulVecLin.domRestrict H.mulVecLin.ker).range ≤
      finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range := by
  dsimp only
  let D := windowMateDifferences G hG z I
  let H := windowMatrix G hG z I
  let L := windowLabelEquations G hG z I
  let ev (a : ↥I × Bool) := LinearMap.proj (R := K) (φ := fun _ : ↥I × Bool => K) a
  let p : ((↥I × Bool) → K) →ₗ[K] ((↥I) → K) :=
    (4 : K) • LinearMap.pi (fun a : I => ev (a, false) - ev (a, true))
  have hComp : D.mulVecLin.domRestrict H.mulVecLin.ker =
      p.comp (L.mulVecLin.domRestrict H.mulVecLin.ker) := by
    ext x a
    have h := windowLabelEquations_mate_difference G hG z I x.val (a, false)
    change (L *ᵥ x.val) (a, false) - (L *ᵥ x.val) (a, true) =
      2 * ((windowIncidence G hG z I *ᵥ x.val) (a, false) -
        (windowIncidence G hG z I *ᵥ x.val) (a, true)) at h
    change (windowMateDifferences G hG z I *ᵥ x.val) a =
      4 * ((L *ᵥ x.val) (a, false) - (L *ᵥ x.val) (a, true))
    rw [windowMateDifferences_mulVec, h, ← mul_assoc, show (4 : K) * 2 = 1 by decide, one_mul]
  change finrank K (D.mulVecLin.domRestrict H.mulVecLin.ker).range ≤
    finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range
  rw [hComp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- If two proper common exteriors detect each other's absent fan
pair, their two label responses are independent. -/
theorem two_mate_differences_label_rank_ge_two (I : Finset (Fin 7)) (a b : I)
    (x y : windowExterior G hG z I → K)
    (hx : windowMatrix G hG z I *ᵥ x = 0) (hy : windowMatrix G hG z I *ᵥ y = 0)
    (hxAvoid : ∀ w : windowExterior G hG z I, a.val ∈ labelGroups G z hG w.val → x w = 0)
    (hyAvoid : ∀ w : windowExterior G hG z I, b.val ∈ labelGroups G z hG w.val → y w = 0)
    (hxb : (windowMateDifferences G hG z I *ᵥ x) b ≠ 0)
    (hya : (windowMateDifferences G hG z I *ᵥ y) a ≠ 0) :
    let H := windowMatrix G hG z I
    let L := windowLabelEquations G hG z I
    2 ≤ finrank K (L.mulVecLin.domRestrict H.mulVecLin.ker).range := by
  let H := windowMatrix G hG z I
  let D := windowMateDifferences G hG z I
  let F := D.mulVecLin.domRestrict H.mulVecLin.ker
  let u : F.range := ⟨D *ᵥ x, ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩⟩
  let v : F.range := ⟨D *ᵥ y, ⟨⟨y, LinearMap.mem_ker.mpr hy⟩, rfl⟩⟩
  have hxa : (D *ᵥ x) a = 0 := windowMateDifferences_zero_of_avoids G hG z I x a hxAvoid
  have hyb : (D *ᵥ y) b = 0 := windowMateDifferences_zero_of_avoids G hG z I y b hyAvoid
  let c : Fin 2 → F.range := ![u, v]
  have hi : LinearIndependent K c := by
    apply LinearIndependent.pair_iffₛ.mpr
    intro s t s' t' h
    have ha := congrArg (fun w : F.range => w.val a) h
    change s * (D *ᵥ x) a + t * (D *ᵥ y) a = s' * (D *ᵥ x) a + t' * (D *ᵥ y) a at ha
    have hb := congrArg (fun w : F.range => w.val b) h
    change s * (D *ᵥ x) b + t * (D *ᵥ y) b = s' * (D *ᵥ x) b + t' * (D *ᵥ y) b at hb
    simp only [hxa, mul_zero, zero_add] at ha
    simp only [hyb, mul_zero, add_zero] at hb
    exact ⟨mul_right_cancel₀ hxb hb, mul_right_cancel₀ hya ha⟩
  have hR : 2 ≤ finrank K F.range := by simpa using hi.fintype_card_le_finrank
  exact hR.trans (window_mate_difference_rank_le_label_rank G hG z I)

theorem seidel_rank_ge_37_of_two_mate_differences (I : Finset (Fin 7)) (hI : I.card = 5) (a b : I)
    (x y : windowExterior G hG z I → K)
    (hx : windowMatrix G hG z I *ᵥ x = 0) (hy : windowMatrix G hG z I *ᵥ y = 0)
    (hxAvoid : ∀ w : windowExterior G hG z I, a.val ∈ labelGroups G z hG w.val → x w = 0)
    (hyAvoid : ∀ w : windowExterior G hG z I, b.val ∈ labelGroups G z hG w.val → y w = 0)
    (hxb : (windowMateDifferences G hG z I *ᵥ x) b ≠ 0)
    (hya : (windowMateDifferences G hG z I *ᵥ y) a ≠ 0)
    (hWindow : 28 ≤ (windowMatrix G hG z I).rank) : 37 ≤ (seidel G).rank := by
  have h : _ := two_mate_differences_label_rank_ge_two G hG z I a b x y hx hy hxAvoid hyAvoid hxb hya
  have hSplit := window_rank_add_label_rank_eq G hG z I hI
  have hBudget := seidel_add_window_rank_ge_principal_label_kernel_rank G hG z I hI
  dsimp only at h hSplit hBudget
  omega

end

end FloodAsymmetryWindowLabelRanks

end

section

/-!
# Constant directions in exterior windows

After eliminating the fan, the indicator of an exterior avoiding a set
of fan groups has the same image as the indicator of the opposite
exterior. Nine-site projections also give integral eigenvectors.
-/

namespace FloodAsymmetryWindowConstants

open Finset Matrix Module
open FloodGraphFoundation FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryWindowBalance FloodAsymmetryOppositeGram
open FloodAsymmetryOppositeCut FloodAsymmetryKernelLift FloodAsymmetryWindowLabelRanks

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

private def indicator {T R : Type*} [DecidableEq T] [Zero R] [One R] (S : Finset T) : T → R :=
  fun u => if u ∈ S then 1 else 0

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

private theorem exterior_indicator_decomposition (I : Finset (Fin 7)) :
    let f : Fan G z → K := fun a => if fanGroup G z hG a ∈ I then 1 else 0
    indicator (disjointExterior G z hG I) =
      (fun _ => 1) + indicator (oppositeRows G hG z I) - (fanIncidence G z)ᵀ *ᵥ f := by
  intro f
  funext w
  obtain ⟨a, b, hab, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG w)
  have hB : ((fanIncidence G z)ᵀ *ᵥ f) w = f a + f b :=
    fanIncidence_dot_labels G z w a b hab hLabels f
  have hGroups : labelGroups G z hG w = {fanGroup G z hG a, fanGroup G z hG b} := by
    simp [labelGroups, hLabels]
  change indicator (disjointExterior G z hG I) w =
    1 + indicator (oppositeRows G hG z I) w - ((fanIncidence G z)ᵀ *ᵥ f) w
  rw [hB]
  by_cases ha : fanGroup G z hG a ∈ I <;> by_cases hb : fanGroup G z hG b ∈ I <;>
    simp [indicator, f, disjointExterior, hGroups, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, ha, hb]

/-- Avoiding the groups and using only those groups give the same
Schur image of the indicator vector. -/
theorem exteriorSchur_mulVec_avoiding_indicator (I : Finset (Fin 7)) :
    exteriorSchur G z *ᵥ (fun w => if w ∈ disjointExterior G z hG I then 1 else 0) =
      exteriorSchur G z *ᵥ (fun w => if w ∈ oppositeRows G hG z I then 1 else 0) := by
  let H := exteriorSchur G z
  let B := fanIncidence G z
  let u : Fan G z → K := fun _ => 1
  have hBT : H * Bᵀ = 0 := exteriorSchur_mul_fanIncidence_transpose G z hG
  have hOne : (fun _ : Outer G z => (1 : K)) = (4 : K) • (Bᵀ *ᵥ u) := by
    funext w
    change (1 : K) = 4 * ∑ a, fanIncidence G z a w * u a
    simp only [u, mul_one]
    rw [fanIncidence_column_sum G z hG]
    decide
  have hHOne : H *ᵥ (fun _ => 1) = 0 := by
    rw [hOne, mulVec_smul, mulVec_mulVec, hBT, zero_mulVec, smul_zero]
  change H *ᵥ indicator (disjointExterior G z hG I) =
    H *ᵥ indicator (oppositeRows G hG z I)
  rw [exterior_indicator_decomposition G hG z I, mulVec_sub, mulVec_add,
    hHOne, zero_add, mulVec_mulVec, hBT, zero_mulVec, sub_zero]

private theorem windowIncidence_one (I : Finset (Fin 7)) (hI : I.card = 5) :
    windowIncidence G hG z I *ᵥ 1 = 1 := by
  funext a
  have h := oppositeIncidence_row_sum G hG z I a
  dsimp only at h
  rw [hI] at h
  change (∑ v : windowExterior G hG z I, windowIncidence G hG z I a v * 1) = 1
  simp only [mul_one]
  exact h.trans (by decide)

/-- For five retained groups, every vector in the label kernel is
the sum of a balanced vector and a constant vector on the window. -/
theorem window_label_kernel_eq_sup_constant (I : Finset (Fin 7)) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let L := windowLabelEquations G hG z I
    let B := windowIncidence G hG z I
    L.mulVecLin.ker = B.mulVecLin.ker ⊔ Submodule.span K ({(1 : W → K)} : Set (W → K)) := by
  dsimp only
  let W := windowExterior G hG z I
  let B := windowIncidence G hG z I
  let L := windowLabelEquations G hG z I
  let P := Submodule.span K ({(1 : W → K)} : Set (W → K))
  have hB := windowIncidence_one G hG z I hI
  have hCount : Fintype.card W = 40 := by
    rw [show Fintype.card W = W.card by simp, show W = disjointExterior G z hG (univ \ I) from rfl,
      card_disjointExterior_eq, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin, hI]
    decide
  change L.mulVecLin.ker = B.mulVecLin.ker ⊔ P
  apply le_antisymm
  · intro x hx
    have hEq := (windowLabelEquations_mulVec_eq_zero_iff G hG z I hI x).mp
      (LinearMap.mem_ker.mp hx)
    let c := (3 : K) * ∑ w, x w
    have hBx : B *ᵥ x = c • (1 : I × Bool → K) := by
      funext a
      simpa [c] using hEq a
    let y := x - c • (1 : W → K)
    have hy : y ∈ B.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      change B *ᵥ (x - c • 1) = 0
      rw [mulVec_sub, mulVec_smul, hB, hBx, sub_self]
    exact Submodule.mem_sup.mpr ⟨y, hy, c • 1,
      P.smul_mem c (Submodule.subset_span (Set.mem_singleton _)), sub_add_cancel _ _⟩
  · apply sup_le
    · intro x hx
      have hZ : B *ᵥ x = 0 := LinearMap.mem_ker.mp hx
      apply LinearMap.mem_ker.mpr
      change windowLabelEquations G hG z I *ᵥ x = 0
      rw [windowLabelEquations, ← mulVec_mulVec, hZ, mulVec_zero]
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl : x = (1 : W → K) := Set.mem_singleton_iff.mp hx
      apply LinearMap.mem_ker.mpr
      apply (windowLabelEquations_mulVec_eq_zero_iff G hG z I hI _).mpr
      intro a
      rw [hB]
      change (1 : K) = 3 * ∑ w : W, (1 : K)
      simp only [Finset.sum_const, Finset.card_univ, hCount, nsmul_eq_mul, mul_one]
      decide

/-- The full Schur image of the label kernel adds just the image
of the opposite block indicator to the balanced directions. -/
theorem window_label_kernel_schur_range_eq_sup_opposite (I : Finset (Fin 7)) (hI : I.card = 5) :
    let O := Outer G z
    let W := windowExterior G hG z I
    let N := (exteriorSchur G z).submatrix id (Subtype.val : W → O)
    let L := windowLabelEquations G hG z I
    let B := windowIncidence G hG z I
    let c := exteriorSchur G z *ᵥ (fun v => if v ∈ oppositeRows G hG z (univ \ I) then 1 else 0)
    (N.mulVecLin.domRestrict L.mulVecLin.ker).range =
      (N.mulVecLin.domRestrict B.mulVecLin.ker).range ⊔ Submodule.span K ({c} : Set (O → K)) := by
  intro O W
  dsimp only
  let H := exteriorSchur G z
  let N := H.submatrix id (Subtype.val : W → O)
  let c := H *ᵥ (fun v => if v ∈ oppositeRows G hG z (univ \ I) then 1 else 0)
  have hExt : zeroExtend W (1 : W → K) = indicator W := by
    funext v
    by_cases hv : v ∈ W
    · simpa [indicator, hv] using zeroExtend_apply_coe W (1 : W → K) ⟨v, hv⟩
    · simp [zeroExtend_apply_of_notMem, indicator, hv]
  have hc : N.mulVecLin (1 : W → K) = c := by
    change N *ᵥ 1 = c
    rw [← mulVec_zeroExtend H W, hExt]
    exact exteriorSchur_mulVec_avoiding_indicator G hG z (univ \ I)
  change (N.mulVecLin.domRestrict _).range = (N.mulVecLin.domRestrict _).range ⊔
    Submodule.span K ({c} : Set (O → K))
  rw [LinearMap.range_domRestrict, LinearMap.range_domRestrict,
    window_label_kernel_eq_sup_constant G hG z I hI, Submodule.map_sup,
    Submodule.map_span, Set.image_singleton, hc]

/-- The balanced images and the opposite indicator together use
the rank budget of the window. -/
theorem seidel_add_window_rank_ge_balanced_and_opposite (I : Finset (Fin 7)) (hI : I.card = 5) :
    let O := Outer G z
    let W := windowExterior G hG z I
    let N := (exteriorSchur G z).submatrix id (Subtype.val : W → O)
    let B := windowIncidence G hG z I
    let c := exteriorSchur G z *ᵥ (fun v => if v ∈ oppositeRows G hG z (univ \ I) then 1 else 0)
    23 + 2 * finrank K (↑((N.mulVecLin.domRestrict B.mulVecLin.ker).range ⊔
      Submodule.span K ({c} : Set (O → K))) : Type _) ≤
        (seidel G).rank + (windowMatrix G hG z I).rank := by
  have h := seidel_add_window_rank_ge_label_kernel_rank G hG z I hI
  have hs := window_label_kernel_schur_range_eq_sup_opposite G hG z I hI
  dsimp only at hs h ⊢
  rwa [hs] at h

/-- The integer eigenvector obtained by projecting the indicator of
nine sites with the unscaled marking Gram. -/
def nineSiteVector (S : Finset V) : V → ℤ :=
  (3 : ℤ) • indicator S - G.adjMatrix ℤ *ᵥ indicator S + fun _ => 1

private theorem indicator_sum (S : Finset V) : (∑ v : V, indicator (R := ℤ) S v) = (S.card : ℤ) := by
  simp [indicator]

include hG in
theorem nineSiteVector_eigen (S : Finset V) (hS : S.card = 9) :
    G.adjMatrix ℤ *ᵥ nineSiteVector G S = (-4 : ℤ) • nineSiteVector G S := by
  let A := G.adjMatrix ℤ
  let w : V → ℤ := indicator S
  let u : V → ℤ := fun _ => 1
  have hA := adjacency_equation G ℤ hG
  change A * A + A = (12 : ℤ) • 1 + (2 : ℤ) • of (fun _ _ => 1) at hA
  have hJ : (of (fun _ _ : V => (1 : ℤ))) *ᵥ w = (9 : ℤ) • u := by
    funext v
    have hw : (∑ i : V, w i) = 9 := by rw [indicator_sum S, hS]; rfl
    simp [mulVec, dotProduct, u, hw]
  have hAA : A *ᵥ (A *ᵥ w) + A *ᵥ w = (12 : ℤ) • w + (18 : ℤ) • u := by
    rw [mulVec_mulVec, ← add_mulVec, hA, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
      hJ, smul_smul]
    rfl
  have hAu : A *ᵥ u = (14 : ℤ) • u := by
    funext v
    simpa [A, u] using SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℤ)
      (a := 1) hG.regular (v := v)
  change A *ᵥ ((3 : ℤ) • w - A *ᵥ w + u) = (-4 : ℤ) • ((3 : ℤ) • w - A *ᵥ w + u)
  rw [mulVec_add, mulVec_sub, mulVec_smul, hAu, eq_sub_of_add_eq hAA]
  module

include hG in
theorem nineSiteVector_sum (S : Finset V) (hS : S.card = 9) :
    (∑ v : V, nineSiteVector G S v) = 0 := by
  let A := G.adjMatrix ℤ
  let u : V → ℤ := fun _ => 1
  let n := nineSiteVector G S
  have hAu : A *ᵥ u = (14 : ℤ) • u := by
    funext v
    simpa [A, u] using SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℤ)
      (a := 1) hG.regular (v := v)
  have h := congrArg (fun v : V → ℤ => u ⬝ᵥ v) (nineSiteVector_eigen G hG S hS)
  change u ⬝ᵥ (A *ᵥ n) = u ⬝ᵥ ((-4 : ℤ) • n) at h
  rw [dotProduct_mulVec, ← mulVec_transpose, G.transpose_adjMatrix, hAu,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hs : u ⬝ᵥ n = ∑ v : V, n v := by simp [u, dotProduct]
  rw [hs] at h
  change (∑ v : V, n v) = 0
  omega

include hG in
theorem nineSiteVector_norm (S : Finset V) (hS : S.card = 9) :
    (∑ v : V, nineSiteVector G S v ^ 2) = 7 * ∑ v ∈ S, nineSiteVector G S v := by
  let A := G.adjMatrix ℤ
  let u : V → ℤ := fun _ => 1
  let w : V → ℤ := indicator S
  let n := nineSiteVector G S
  have hSum : n ⬝ᵥ u = 0 := by
    simpa [u, dotProduct, n] using nineSiteVector_sum G hG S hS
  have he : A *ᵥ n = (-4 : ℤ) • n := nineSiteVector_eigen G hG S hS
  calc
    (∑ v : V, n v ^ 2) = n ⬝ᵥ n := by simp [dotProduct, pow_two]
    _ = n ⬝ᵥ ((3 : ℤ) • w - A *ᵥ w + u) := rfl
    _ = 7 * (n ⬝ᵥ w) := by
      rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose,
        G.transpose_adjMatrix, he, smul_dotProduct, hSum]
      ring
    _ = 7 * ∑ v ∈ S, n v := by
      simp only [dotProduct, w, indicator, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      simp

omit [DecidableEq V] in
/-- An integral eigenvector of sum zero and squared norm at most
fourteen has coefficients in {−1,0,1}. -/
theorem eigen_coefficients_of_small_norm (n : V → ℤ)
    (hEigen : G.adjMatrix ℤ *ᵥ n = (-4 : ℤ) • n) (hSum : (∑ v, n v) = 0)
    (hNorm : (∑ v, n v ^ 2) ≤ 14) (v : V) : -1 ≤ n v ∧ n v ≤ 1 := by
  let p (w : V) : ℤ := max (n w) 0
  let m (w : V) : ℤ := max (-n w) 0
  have hPos (w : V) : 0 ≤ p w := le_max_right _ _
  have hNeg (w : V) : 0 ≤ m w := le_max_right _ _
  have hParts (w : V) : p w - m w = n w := by
    dsimp [p, m]
    omega
  have hMass : (∑ w, p w) = ∑ w, m w := by
    have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun w _ => hParts w)
    rw [Finset.sum_sub_distrib, hSum, sub_eq_zero] at h
    exact h
  have hSq (w : V) : p w + m w ≤ n w ^ 2 := by
    by_cases h : 0 ≤ n w
    · change max (n w) 0 + max (-n w) 0 ≤ n w ^ 2
      rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      by_cases h0 : n w = 0
      · simp [h0]
      · have h1 : 0 ≤ n w - 1 := by omega
        nlinarith [mul_nonneg h h1]
    · have hn : 0 ≤ -n w := by omega
      change max (n w) 0 + max (-n w) 0 ≤ n w ^ 2
      rw [max_eq_right (by omega : n w ≤ 0), max_eq_left hn, zero_add]
      have h1 : 0 ≤ -n w - 1 := by omega
      nlinarith [mul_nonneg hn h1]
  have hM := Finset.sum_le_sum (s := (univ : Finset V)) (fun w _ => hSq w)
  rw [Finset.sum_add_distrib] at hM
  have hAdj := congrFun hEigen v
  simp only [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hAdj
  rw [← Finset.sum_congr (s₁ := G.neighborFinset v) rfl (fun w _ => hParts w),
    Finset.sum_sub_distrib] at hAdj
  have hp := Finset.sum_nonneg (s := G.neighborFinset v) (fun w _ => hPos w)
  have hm := Finset.sum_nonneg (s := G.neighborFinset v) (fun w _ => hNeg w)
  have hpLe := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (G.neighborFinset v)) (fun w _ _ => hPos w)
  have hmLe := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (G.neighborFinset v)) (fun w _ _ => hNeg w)
  omega

/-- Each positive site of a norm-fourteen eigenvector has four
negative neighbors. A neighbor which is not negative sees just
one positive site. -/
theorem eigen_norm_fourteen_neighbors (hG : G.IsSRGWith 99 14 1 2) (n : V → ℤ)
    (hEigen : G.adjMatrix ℤ *ᵥ n = (-4 : ℤ) • n) (hSum : (∑ v, n v) = 0)
    (hNorm : (∑ v, n v ^ 2) = 14) (u : V) (hu : n u = 1) :
    let p : V → ℤ := fun v => if n v = 1 then 1 else 0
    let m : V → ℤ := fun v => if n v = -1 then 1 else 0
    (∑ v, m v) = 7 ∧
      (G.adjMatrix ℤ *ᵥ p) u = 0 ∧ (G.adjMatrix ℤ *ᵥ m) u = 4 ∧
      ∀ v, G.Adj u v → n v ≠ -1 → (G.adjMatrix ℤ *ᵥ p) v = 1 := by
  dsimp only
  let A := G.adjMatrix ℤ
  let p : V → ℤ := fun v => if n v = 1 then 1 else 0
  let m : V → ℤ := fun v => if n v = -1 then 1 else 0
  have hCoeff := eigen_coefficients_of_small_norm G n hEigen hSum hNorm.le
  have hParts (v : V) : p v - m v = n v ∧ p v + m v = n v ^ 2 := by
    have hr : n v = -1 ∨ n v = 0 ∨ n v = 1 := by have := hCoeff v; omega
    rcases hr with h | h | h <;> simp [p, m, h]
  have hDiff := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => (hParts v).1)
  have hAdd := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => (hParts v).2)
  rw [Finset.sum_sub_distrib, hSum] at hDiff
  rw [Finset.sum_add_distrib, hNorm] at hAdd
  have hpSum : (∑ v, p v) = 7 := by omega
  have hmSum : (∑ v, m v) = 7 := by omega
  have hSplit : A *ᵥ p - A *ᵥ m = (-4 : ℤ) • n := by
    rw [← mulVec_sub, show p - m = n from funext (fun v => (hParts v).1)]
    exact hEigen
  have hpn (v : V) : 0 ≤ (A *ᵥ p) v := by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    exact Finset.sum_nonneg (fun w _ => by dsimp [p]; split <;> norm_num)
  have hmn (v : V) : 0 ≤ (A *ᵥ m) v := by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    exact Finset.sum_nonneg (fun w _ => by dsimp [m]; split <;> norm_num)
  have hNegAdj (v : V) (hv : n v = -1) : 4 ≤ (A *ᵥ p) v := by
    have he := congrFun hSplit v
    change (A *ᵥ p) v - (A *ᵥ m) v = -4 * n v at he
    rw [hv] at he
    have := hmn v
    omega
  have hPu : p u = 1 := by simp [p, hu]
  have hPone (v : V) (hv : v ∈ G.neighborFinset u) : 1 ≤ (A *ᵥ p) v := by
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    rw [SimpleGraph.adjMatrix_mulVec_apply, ← hPu]
    exact Finset.single_le_sum (f := p) (fun w _ => by dsimp [p]; split <;> norm_num) hmem
  let f (v : V) := (A *ᵥ p) v - 1 - 3 * m v
  have hf (v : V) (hv : v ∈ G.neighborFinset u) : 0 ≤ f v := by
    by_cases h : n v = -1
    · have hm : m v = 1 := by simp [m, h]
      have := hNegAdj v h
      change 0 ≤ (A *ᵥ p) v - 1 - 3 * m v
      omega
    · have hm : m v = 0 := by simp [m, h]
      have := hPone v hv
      change 0 ≤ (A *ᵥ p) v - 1 - 3 * m v
      omega
  have hQuad := congrFun (congrArg (fun M : Matrix V V ℤ => M *ᵥ p)
    (adjacency_equation G ℤ hG)) u
  change ((A * A + A) *ᵥ p) u = (((12 : ℤ) • 1 + (2 : ℤ) • of (fun _ _ => 1)) *ᵥ p) u at hQuad
  simp only [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hQuad
  have hJ : (of (fun _ _ : V => (1 : ℤ)) *ᵥ p) u = 7 := by
    simpa [mulVec, dotProduct] using hpSum
  have hSquared : (∑ v ∈ G.neighborFinset u, (A *ᵥ p) v) + (A *ᵥ p) u = 26 := by
    have hA := G.adjMatrix_mulVec_apply u (A *ᵥ p)
    rw [hA, hJ, hPu] at hQuad
    omega
  have hs := congrFun hSplit u
  change (A *ᵥ p) u - (A *ᵥ m) u = -4 * n u at hs
  rw [hu] at hs
  have hF : (∑ v ∈ G.neighborFinset u, f v) = -4 * (A *ᵥ p) u := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, G.card_neighborFinset_eq_degree, hG.regular u]
    have hm : (A *ᵥ m) u = ∑ v ∈ G.neighborFinset u, m v := G.adjMatrix_mulVec_apply u m
    omega
  have hSumF := Finset.sum_nonneg hf
  have hP0 : (A *ᵥ p) u = 0 := by have := hpn u; omega
  have hM4 : (A *ᵥ m) u = 4 := by omega
  refine ⟨hmSum, hP0, hM4, fun v hadj hv => ?_⟩
  rw [hP0, mul_zero] at hF
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hF v
    ((G.mem_neighborFinset u v).mpr hadj)
  have hm : m v = 0 := by simp [m, hv]
  change (A *ᵥ p) v - 1 - 3 * m v = 0 at hZero
  change (A *ᵥ p) v = 1
  omega

theorem eigen_norm_fourteen_common_negative (hG : G.IsSRGWith 99 14 1 2) (n : V → ℤ)
    (hEigen : G.adjMatrix ℤ *ᵥ n = (-4 : ℤ) • n) (hSum : (∑ v, n v) = 0)
    (hNorm : (∑ v, n v ^ 2) = 14) {u v a : V} (huv : u ≠ v)
    (hu : n u = 1) (hv : n v = 1) (hau : G.Adj a u) (hav : G.Adj a v) : n a = -1 := by
  by_contra h
  have hs := (eigen_norm_fourteen_neighbors G hG n hEigen hSum hNorm u hu).2.2.2 a hau.symm h
  let f (z : V) : ℤ := if n z = 1 then 1 else 0
  change (G.adjMatrix ℤ *ᵥ f) a = 1 at hs
  rw [SimpleGraph.adjMatrix_mulVec_apply] at hs
  have hIn : {u, v} ⊆ G.neighborFinset a := by
    exact Finset.insert_subset_iff.mpr
      ⟨(G.mem_neighborFinset a u).mpr hau, Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset a v).mpr hav)⟩
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hIn
    (fun w _ _ => by dsimp [f]; split <;> norm_num)
  simp [Finset.sum_pair huv, f, hu, hv, hs] at hLe

theorem nineSiteVector_apply (S : Finset V) (v : V) :
    nineSiteVector G S v =
      3 * (if v ∈ S then 1 else 0) + 1 - ((G.neighborFinset v ∩ S).card : ℤ) := by
  have hDeg : (G.adjMatrix ℤ *ᵥ indicator S) v = ((G.neighborFinset v ∩ S).card : ℤ) := by
    rw [G.adjMatrix_mulVec_apply, show (fun v => indicator (R := ℤ) S v) =
      (fun v => if v ∈ S then 1 else 0) from rfl, Finset.sum_boole]
    congr 1
  change 3 * (if v ∈ S then 1 else 0) - (G.adjMatrix ℤ *ᵥ indicator S) v + 1 = _
  rw [hDeg]
  ring

/-- A nine-site subgraph of degree sum 34 cannot have two distinct
degree-three vertices sharing a degree-four neighbor inside it. -/
theorem nine_sites_degree_obstruction (hG : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (hS : S.card = 9) (hDegree : (∑ v ∈ S, (G.neighborFinset v ∩ S).card) = 34)
    {u v a : V} (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ S) (huv : u ≠ v)
    (hU : (G.neighborFinset u ∩ S).card = 3) (hV : (G.neighborFinset v ∩ S).card = 3)
    (hA : (G.neighborFinset a ∩ S).card = 4) (hau : G.Adj a u) (hav : G.Adj a v) : False := by
  let n := nineSiteVector G S
  have hLocal (x : V) (hx : x ∈ S) : n x = 4 - ((G.neighborFinset x ∩ S).card : ℤ) := by
    simpa [n, hx] using nineSiteVector_apply G S x
  have hNorm : (∑ x, n x ^ 2) = 14 := by
    change (∑ x, nineSiteVector G S x ^ 2) = 14
    rw [nineSiteVector_norm G hG S hS]
    change 7 * (∑ x ∈ S, n x) = 14
    rw [Finset.sum_congr rfl hLocal, Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul,
      ← Nat.cast_sum, hDegree]
    norm_num
  have hnu : n u = 1 := by rw [hLocal u hu, hU]; decide
  have hnv : n v = 1 := by rw [hLocal v hv, hV]; decide
  have hna : n a = 0 := by rw [hLocal a ha, hA]; decide
  have hNeg := eigen_norm_fourteen_common_negative G hG n (nineSiteVector_eigen G hG S hS)
    (nineSiteVector_sum G hG S hS) hNorm huv hnu hnv hau hav
  omega

end

end FloodAsymmetryWindowConstants

end

section

/-!
# Comparing the three restrictions of an exterior Gram matrix

If three windows agree with a proposed Gram on their indicators, the
undetected cross block is skew. A nonzero such block needs at least four
ranks in the residual form after the common coordinates are eliminated.
-/

namespace FloodAsymmetryThreeWindowGrams

open Finset Matrix Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryWindowConstants

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem rank_ge_two_of_skew_ne_zero {I : Type*} [Fintype I] (C : Matrix I I K)
    (hSkew : Cᵀ = -C) (hNonzero : C ≠ 0) : 2 ≤ C.rank := by
  classical
  have hAnti (i j : I) : C j i = -C i j := congrFun (congrFun hSkew i) j
  have hDiag (i : I) : C i i = 0 := by
    have h := hAnti i i
    have hTwo : 2 * C i i = 0 := by linear_combination h
    exact (mul_eq_zero.mp hTwo).resolve_left (by decide)
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (by ext i j; exact h i j)
  let a : Fin 2 → I := ![i, j]
  let D := C.submatrix a a
  have hDet : D.det = C i j ^ 2 := by
    rw [det_fin_two]
    change C i i * C j j - C i j * C j i = C i j ^ 2
    rw [hDiag, hDiag, hAnti i j]
    ring
  have hU : IsUnit D := (isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hDet]; exact pow_ne_zero _ hij))
  have hRank : D.rank = 2 := by rw [rank_of_isUnit _ hU, Fintype.card_fin]
  exact hRank ▸ rank_submatrix_le C a a

/-- A nonzero cross pairing concealed by the three restrictions
uses at least four ranks within the first two families. -/
theorem column_gram_rank_ge_four_of_three_isotropic_restrictions {O I : Type*} [Fintype O] [Fintype I]
    (R : Matrix O O K) (hSym : Rᵀ = R) (X Y Z : Matrix O I K)
    (hX : Xᵀ * (R * X) = 0) (hY : Yᵀ * (R * Y) = 0)
    (hZ : Zᵀ * (R * Z) = 0) (hSum : R * (X + Y + Z) = 0)
    (hCross : Xᵀ * (R * Y) ≠ 0) : 4 ≤ ((fromCols X Y)ᵀ * (R * fromCols X Y)).rank := by
  let C := Xᵀ * (R * Y)
  have hC : Cᵀ = Yᵀ * (R * X) := by
    dsimp only [C]
    simp only [transpose_mul, transpose_transpose, hSym, Matrix.mul_assoc]
  have hRight : R * (X + Y) = -(R * Z) := by
    rw [Matrix.mul_add] at hSum
    exact add_eq_zero_iff_eq_neg.mp hSum
  have hLeft : (X + Y)ᵀ * R = -(Zᵀ * R) := by
    have h := congrArg transpose hRight
    simpa only [transpose_mul, hSym, transpose_neg] using h
  have hCombined : (X + Y)ᵀ * (R * (X + Y)) = 0 := by
    calc
      _ = ((X + Y)ᵀ * R) * (X + Y) := (Matrix.mul_assoc _ _ _).symm
      _ = (-Zᵀ) * (R * (X + Y)) := by rw [hLeft, Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul]
      _ = Zᵀ * (R * Z) := by rw [hRight, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      _ = 0 := hZ
  have hAdd : C + Cᵀ = 0 := by
    rw [hC]
    rw [add_comm]
    simpa only [transpose_add, Matrix.mul_add, Matrix.add_mul, hX, hY, zero_add, add_zero] using hCombined
  have hSkew : Cᵀ = -C := add_eq_zero_iff_eq_neg.mp (by rw [add_comm]; exact hAdd)
  have hCtwo := rank_ge_two_of_skew_ne_zero C hSkew hCross
  have hGram : (fromCols X Y)ᵀ * (R * fromCols X Y) = fromBlocks 0 C Cᵀ 0 := by
    rw [transpose_fromCols, mul_fromCols, fromRows_mul_fromCols, hX, hY, hC]
  have hFlip : (fromBlocks 0 C Cᵀ 0).submatrix id (Sum.swap : I ⊕ I → I ⊕ I) = fromBlocks C 0 0 Cᵀ := by
    ext a b
    cases a <;> cases b <;> rfl
  have hb := rank_submatrix_le (fromBlocks 0 C Cᵀ 0) id (Sum.swap : I ⊕ I → I ⊕ I)
  rw [hFlip, rank_block_diagonal, rank_transpose] at hb
  rw [hGram]
  omega

/-- A discrepancy invisible in the three restrictions costs at
least four ranks in the ambient residual. -/
theorem rank_ge_four_of_three_isotropic_restrictions {O I : Type*} [Fintype O] [Fintype I]
    (R : Matrix O O K) (hSym : Rᵀ = R) (X Y Z : Matrix O I K)
    (hX : Xᵀ * (R * X) = 0) (hY : Yᵀ * (R * Y) = 0)
    (hZ : Zᵀ * (R * Z) = 0) (hSum : R * (X + Y + Z) = 0)
    (hCross : Xᵀ * (R * Y) ≠ 0) : 4 ≤ R.rank :=
  (column_gram_rank_ge_four_of_three_isotropic_restrictions R hSym X Y Z hX hY hZ hSum hCross).trans
    ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

/-- Eliminating a principal system leaves a symmetric residual.
The solution of the contact equations need not be specified by an
explicit inverse in the statement. -/
theorem principal_residual_symmetric {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O O K) (hSym : Mᵀ = M) (j : I → O) (X : Matrix I O K)
    (hSol : M.submatrix j j * X = M.submatrix j id) :
    (M - Xᵀ * M.submatrix j id)ᵀ = M - Xᵀ * M.submatrix j id := by
  have hLocal : (M.submatrix j j)ᵀ = M.submatrix j j := by rw [transpose_submatrix, hSym]
  have hCross : (Xᵀ * M.submatrix j id)ᵀ = Xᵀ * M.submatrix j id := by
    rw [← hSol, transpose_mul, transpose_mul, transpose_transpose, hLocal, Matrix.mul_assoc]
  rw [transpose_sub, hSym, hCross]

/-- The rank spent by the eliminated block and its residual fits in
the rank of the original symmetric form. -/
theorem principal_residual_rank_budget {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O O K) (hSym : Mᵀ = M) (j : I → O) (X : Matrix I O K)
    (hSol : M.submatrix j j * X = M.submatrix j id) :
    (M.submatrix j j).rank + (M - Xᵀ * M.submatrix j id).rank ≤ M.rank := by
  classical
  let D := M.submatrix j j
  let P := M.submatrix j id
  have hLocal : Dᵀ = D := by
    change (M.submatrix j j)ᵀ = M.submatrix j j
    rw [transpose_submatrix, hSym]
  have hP : Pᵀ = M.submatrix id j := by
    change (M.submatrix j id)ᵀ = M.submatrix id j
    rw [transpose_submatrix, hSym]
  have hBlock : fromBlocks D P Pᵀ M = M.submatrix (Sum.elim j id) (Sum.elim j id) := by
    rw [hP]
    ext a b
    cases a <;> cases b <;> rfl
  have hSol' : D * X = P := hSol
  have hCross : Pᵀ * X = Xᵀ * P := by
    calc
      _ = (D * X)ᵀ * X := by rw [hSol']
      _ = Xᵀ * P := by rw [transpose_mul, hLocal, Matrix.mul_assoc, hSol']
  have h := rank_eliminate_block D P X M hLocal hSol
  rw [hCross, hBlock] at h
  exact h.trans (rank_submatrix_le _ _ _)

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- An unordered pair of fan groups labels a block of exterior
vertices. A repeated group has zero indicator. -/
def pairBlockIndicator (a b : Fin 7) : Outer G z → K :=
  fun v => if v ∈ block G z hG {a, b} then 1 else 0

def pairBlockMatrix : Matrix (Outer G z) (Fin 7 × Fin 7) K :=
  of fun v p => pairBlockIndicator G hG z p.1 p.2 v

/-- Gram of the block indicators. Both orders are kept as indices
so that the comparison can use ordinary submatrices. -/
def pairBlockGram (R : Matrix (Outer G z) (Outer G z) K) : Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) K :=
  (pairBlockMatrix G hG z)ᵀ * (R * pairBlockMatrix G hG z)

theorem pairBlockGram_rank_le (R : Matrix (Outer G z) (Outer G z) K) :
    (pairBlockGram G hG z R).rank ≤ R.rank :=
  (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

private theorem pairBlockGram_submatrix (R : Matrix (Outer G z) (Outer G z) K)
    {I : Type*} (f : I → Fin 7 × Fin 7) :
    let U := (pairBlockMatrix G hG z).submatrix id f
    Uᵀ * (R * U) = (pairBlockGram G hG z R).submatrix f f := by
  dsimp only
  rw [transpose_submatrix]
  unfold pairBlockGram
  rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
    Matrix.submatrix_mul _ _ id id f Function.bijective_id]
  rfl

theorem pairBlockIndicator_comm (a b : Fin 7) :
    pairBlockIndicator G hG z a b = pairBlockIndicator G hG z b a := by
  unfold pairBlockIndicator
  rw [Finset.pair_comm a b]

theorem pairBlockIndicator_self (a : Fin 7) : pairBlockIndicator G hG z a a = 0 := by
  funext v
  have hNe : labelGroups G z hG v ≠ ({a} : Finset (Fin 7)) := by
    intro h
    have hCard := card_labelGroups G z hG v
    rw [h, Finset.card_singleton] at hCard
    omega
  simp [pairBlockIndicator, hNe]

private theorem pair_eq_pair_rhs {a b c : Fin 7} (h : ({a, b} : Finset (Fin 7)) = {a, c})
    (hac : a ≠ c) : b = c := by
  have hc : c ∈ ({a, b} : Finset (Fin 7)) := by rw [h]; simp
  exact ((Finset.mem_insert.mp hc).resolve_left hac.symm |> Finset.mem_singleton.mp).symm

private theorem pairBlockIndicator_star_apply (a : Fin 7) (v : Outer G z) :
    (∑ b : Fin 7, pairBlockIndicator G hG z a b v) =
      if a ∈ labelGroups G z hG v then 1 else 0 := by
  let L := labelGroups G z hG v
  have hL : L.card = 2 := card_labelGroups G z hG v
  by_cases ha : a ∈ L
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (L.erase a).card = 1 by
      rw [Finset.card_erase_of_mem ha, hL])
    have hNe : a ≠ b := by
      have hMem : b ∈ L.erase a := by rw [hb]; simp
      exact (Finset.mem_erase.mp hMem).1.symm
    have hPair : L = {a, b} := by
      calc
        L = insert a (L.erase a) := (Finset.insert_erase ha).symm
        _ = _ := by rw [hb]
    rw [if_pos ha]
    calc
      _ = pairBlockIndicator G hG z a b v := by
        apply Finset.sum_eq_single b
        · intro c _ hcb
          have hNot : v ∉ block G z hG {a, c} := by
            intro hMem
            exact hcb (pair_eq_pair_rhs (((mem_block G z hG {a, c} v).mp hMem).symm.trans hPair) hNe)
          simp [pairBlockIndicator, hNot]
        · simp
      _ = 1 := by
        have hMem : v ∈ block G z hG {a, b} := (mem_block G z hG {a, b} v).mpr hPair
        simp [pairBlockIndicator, hMem]
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro b _
    have hNot : v ∉ block G z hG {a, b} := by
      intro hv
      apply ha
      change a ∈ labelGroups G z hG v
      rw [(mem_block G z hG {a, b} v).mp hv]
      simp
    simp [pairBlockIndicator, hNot]

/-- Summing the blocks incident to a group gives its two label
indicators, hence vanishes for every form annihilating the fan. -/
theorem pairBlockIndicator_star (a : Fin 7) :
    (∑ b : Fin 7, pairBlockIndicator G hG z a b) =
      (fanIncidence G z)ᵀ *ᵥ (fun l => if fanGroup G z hG l = a then 1 else 0) := by
  funext v
  rw [Finset.sum_apply, pairBlockIndicator_star_apply G hG z a v]
  obtain ⟨p, q, hpq, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG v)
  have hGroup : labelGroups G z hG v = {fanGroup G z hG p, fanGroup G z hG q} := by
    simp [labelGroups, hLabels]
  have hNe : fanGroup G z hG p ≠ fanGroup G z hG q := by
    intro h
    have hCard := card_labelGroups G z hG v
    rw [hGroup, h] at hCard
    simp at hCard
  let f : Fan G z → K := fun l => if fanGroup G z hG l = a then 1 else 0
  change (if a ∈ labelGroups G z hG v then 1 else 0) =
    ∑ l, fanIncidence G z l v * f l
  rw [fanIncidence_dot_labels G z v p q hpq hLabels, hGroup]
  by_cases hp : fanGroup G z hG p = a
  · have hq : fanGroup G z hG q ≠ a := fun e => hNe (hp.trans e.symm)
    simp [f, hp, hq]
  · by_cases hq : fanGroup G z hG q = a
    · simp [f, hp, Ne.symm hp, hq]
    · simp [f, hp, Ne.symm hp, hq, Ne.symm hq]

/-- The residual preserves any linear relations \(M * B = 0\) of
the ambient form. -/
theorem principal_residual_annihilates {O I J : Type*} [Fintype O] [Fintype I]
    (M : Matrix O O K) (j : I → O) (X : Matrix I O K) (B : Matrix O J K)
    (hB : M * B = 0) :
    (M - Xᵀ * M.submatrix j id) * B = 0 := by
  have hP : M.submatrix j id * B = 0 := by
    ext i a
    exact congrFun (congrFun hB (j i)) a
  rw [Matrix.sub_mul, hB, Matrix.mul_assoc, hP, Matrix.mul_zero, sub_zero]

/-- The coordinate span of the block indicators visible with the
retained groups \(I\). -/
def blockIndicatorSpan (I : Finset (Fin 7)) : Submodule K (Outer G z → K) :=
  Submodule.span K {x | ∃ a ∈ I, ∃ b ∈ I, x = pairBlockIndicator G hG z a b}

private theorem pair_mem_blockIndicatorSpan {I : Finset (Fin 7)} {a b : Fin 7}
    (ha : a ∈ I) (hb : b ∈ I) :
    pairBlockIndicator G hG z a b ∈ blockIndicatorSpan G hG z I :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Agreement of two Gram matrices on the blocks visible in a
window, expressed as vanishing of their residual pairing. -/
def residual_zero_on_blocks (R : Matrix (Outer G z) (Outer G z) K)
    (I : Finset (Fin 7)) : Prop :=
  ∀ x ∈ blockIndicatorSpan G hG z I, ∀ y ∈ blockIndicatorSpan G hG z I,
    x ⬝ᵥ (R *ᵥ y) = 0

private theorem pairBlockIndicator_split_star (i j k a : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    (∑ b : Fin 7, pairBlockIndicator G hG z a b) =
      pairBlockIndicator G hG z a i + pairBlockIndicator G hG z a j +
        pairBlockIndicator G hG z a k + ∑ b ∈ F, pairBlockIndicator G hG z a b := by
  intro F
  have hAll : (univ : Finset (Fin 7)) = insert i (insert j (insert k F)) := by
    ext b
    simp [F]
    tauto
  have hi : i ∉ insert j (insert k F) := by simp [F, hij, hik]
  have hj : j ∉ insert k F := by simp [F, hjk]
  have hk : k ∉ F := by simp [F]
  let q := pairBlockIndicator G hG z a
  calc
    (∑ b : Fin 7, q b) = ∑ b ∈ insert i (insert j (insert k F)), q b :=
      congrArg (fun S : Finset (Fin 7) => ∑ b ∈ S, q b) hAll
    _ = q i + q j + q k + ∑ b ∈ F, q b := by
      rw [sum_insert hi, sum_insert hj, sum_insert hk]
      abel

/-- If the three original windows agree on their block Grams and
fewer than four exterior ranks are left, the cross pairing of the
blocks attached to the first two omitted groups also agrees. -/
private theorem residual_cross_eq_zero_of_three_block_restrictions
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R)
    (hFan : R * (fanIncidence G z)ᵀ = 0) (hRank : (pairBlockGram G hG z R).rank ≤ 3)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    residual_zero_on_blocks G hG z R (insert i F) →
    residual_zero_on_blocks G hG z R (insert j F) →
    residual_zero_on_blocks G hG z R (insert k F) →
    ∀ a ∈ F, ∀ b ∈ F,
      pairBlockIndicator G hG z i a ⬝ᵥ (R *ᵥ pairBlockIndicator G hG z j b) = 0 := by
  dsimp only
  intro hi hj hk a ha b hb
  let F := (univ : Finset (Fin 7)) \ {i, j, k}
  let q := pairBlockIndicator G hG z
  let X : Matrix (Outer G z) (↥F) K := of (fun v a => q i a.val v)
  let Y : Matrix (Outer G z) (↥F) K := of (fun v a => q j a.val v)
  let Z : Matrix (Outer G z) (↥F) K := of (fun v a => (q k a.val + ∑ b ∈ F, q a.val b) v)
  have hX : Xᵀ * (R * X) = 0 := by
    ext s t
    exact hi _ (pair_mem_blockIndicatorSpan G hG z (mem_insert_self _ _) (mem_insert_of_mem s.property))
      _ (pair_mem_blockIndicatorSpan G hG z (mem_insert_self _ _) (mem_insert_of_mem t.property))
  have hY : Yᵀ * (R * Y) = 0 := by
    ext s t
    exact hj _ (pair_mem_blockIndicatorSpan G hG z (mem_insert_self _ _) (mem_insert_of_mem s.property))
      _ (pair_mem_blockIndicatorSpan G hG z (mem_insert_self _ _) (mem_insert_of_mem t.property))
  have hColZ (s : ↥F) : q k s.val + (∑ b ∈ F, q s.val b) ∈ blockIndicatorSpan G hG z (insert k F) :=
    Submodule.add_mem _ (pair_mem_blockIndicatorSpan G hG z (mem_insert_self _ _) (mem_insert_of_mem s.property))
      (Submodule.sum_mem _ fun b hb => pair_mem_blockIndicatorSpan G hG z
        (mem_insert_of_mem s.property) (mem_insert_of_mem hb))
  have hZ : Zᵀ * (R * Z) = 0 := by
    ext s t
    exact hk _ (hColZ s) _ (hColZ t)
  have hSum : R * (X + Y + Z) = 0 := by
    ext v s
    change (R *ᵥ (fun v => (X + Y + Z) v s)) v = 0
    have hEq : (fun v => (X + Y + Z) v s) = ∑ b : Fin 7, q s.val b := by
      change q i s.val + q j s.val + (q k s.val + ∑ b ∈ F, q s.val b) = _
      rw [pairBlockIndicator_split_star G hG z i j k s.val hij hik hjk,
        show q i s.val = q s.val i from pairBlockIndicator_comm G hG z i s.val,
        show q j s.val = q s.val j from pairBlockIndicator_comm G hG z j s.val,
        show q k s.val = q s.val k from pairBlockIndicator_comm G hG z k s.val]
      change q s.val i + q s.val j + (q s.val k + ∑ b ∈ F, q s.val b) =
        q s.val i + q s.val j + q s.val k + ∑ b ∈ F, q s.val b
      abel
    rw [hEq, pairBlockIndicator_star G hG z, mulVec_mulVec, hFan, zero_mulVec]
    rfl
  have hCross : Xᵀ * (R * Y) = 0 := by
    by_contra h
    have hFour := column_gram_rank_ge_four_of_three_isotropic_restrictions R hSym X Y Z hX hY hZ hSum h
    let f : ↥F ⊕ ↥F → Fin 7 × Fin 7 := Sum.elim (fun a => (i, a.val)) (fun a => (j, a.val))
    let U := pairBlockMatrix G hG z
    have hu : fromCols X Y = U.submatrix id f := by
      ext v a
      cases a <;> rfl
    have hGm : (fromCols X Y)ᵀ * (R * fromCols X Y) = (pairBlockGram G hG z R).submatrix f f := by
      rw [hu]
      exact pairBlockGram_submatrix G hG z R f
    rw [hGm] at hFour
    have hb := rank_submatrix_le (pairBlockGram G hG z R) f f
    omega
  exact congrFun (congrFun hCross (⟨a, ha⟩ : ↥F)) (⟨b, hb⟩ : ↥F)

private theorem blockIndicatorSpan_mono {F I : Finset (Fin 7)} (hFI : F ⊆ I) :
    blockIndicatorSpan G hG z F ≤ blockIndicatorSpan G hG z I :=
  Submodule.span_mono (by rintro x ⟨a, ha, b, hb, rfl⟩; exact ⟨a, hFI ha, b, hFI hb, rfl⟩)

private theorem pair_in_common_span_or_arm (F : Finset (Fin 7)) (i : Fin 7)
    {a b : Fin 7} (ha : a ∈ insert i F) (hb : b ∈ insert i F) :
    pairBlockIndicator G hG z a b ∈ blockIndicatorSpan G hG z F ∨
      ∃ c ∈ F, pairBlockIndicator G hG z a b = pairBlockIndicator G hG z i c := by
  rcases mem_insert.mp ha with hai | ha
  · subst a
    rcases mem_insert.mp hb with hbi | hb
    · subst b
      left
      rw [pairBlockIndicator_self G hG z]
      exact Submodule.zero_mem _
    · exact Or.inr ⟨b, hb, rfl⟩
  · rcases mem_insert.mp hb with hbi | hb
    · subst b
      exact Or.inr ⟨a, ha, pairBlockIndicator_comm G hG z a i⟩
    · exact Or.inl (pair_mem_blockIndicatorSpan G hG z ha hb)

private theorem gram_pair_comm {O : Type*} [Fintype O] (R : Matrix O O K) (hSym : Rᵀ = R)
    (x y : O → K) : x ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (R *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hSym, dotProduct_comm]

private def gramFunctional {O : Type*} [Fintype O] (R : Matrix O O K) (x : O → K) : (O → K) →ₗ[K] K where
  toFun y := x ⬝ᵥ (R *ᵥ y)
  map_add' y y' := by rw [mulVec_add, dotProduct_add]
  map_smul' c y := by rw [mulVec_smul, dotProduct_smul]; rfl

private theorem gram_pair_zero_on_spans {O : Type*} [Fintype O] (R : Matrix O O K) (hSym : Rᵀ = R)
    {S T : Set (O → K)} (h : ∀ x ∈ S, ∀ y ∈ T, x ⬝ᵥ (R *ᵥ y) = 0)
    {x y : O → K} (hx : x ∈ Submodule.span K S) (hy : y ∈ Submodule.span K T) :
    x ⬝ᵥ (R *ᵥ y) = 0 := by
  have hS : Submodule.span K S ≤ (gramFunctional R y).ker := Submodule.span_le.mpr (by
    intro u hu
    have hT : Submodule.span K T ≤ (gramFunctional R u).ker :=
      Submodule.span_le.mpr (fun v hv => LinearMap.mem_ker.mpr (h u hu v hv))
    exact LinearMap.mem_ker.mpr ((gram_pair_comm R hSym y u).trans (LinearMap.mem_ker.mp (hT hy))))
  exact (gram_pair_comm R hSym x y).trans (LinearMap.mem_ker.mp (hS hx))

/-- The window agreement is checked on the individual block
indicators. -/
theorem residual_zero_on_blocks_iff
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R) (I : Finset (Fin 7)) :
    residual_zero_on_blocks G hG z R I ↔
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I,
        pairBlockIndicator G hG z a b ⬝ᵥ (R *ᵥ pairBlockIndicator G hG z c d) = 0 := by
  constructor
  · intro h a ha b hb c hc d hd
    exact h _ (pair_mem_blockIndicatorSpan G hG z ha hb) _ (pair_mem_blockIndicatorSpan G hG z hc hd)
  · intro h x hx y hy
    apply gram_pair_zero_on_spans R hSym _ hx hy
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    exact h a ha b hb c hc d hd

private def twoDirections {O : Type*} (x y : O → K) : Matrix O (Fin 2) K :=
  of (fun v i => ![x v, y v] i)

private theorem gram_pair_det_of_rank_le_one {O : Type*} [Fintype O]
    (R : Matrix O O K) (hSym : Rᵀ = R) (x y : O → K)
    (hC : ((twoDirections x y)ᵀ * (R * twoDirections x y)).rank ≤ 1) :
    (x ⬝ᵥ (R *ᵥ x)) * (y ⬝ᵥ (R *ᵥ y)) = (x ⬝ᵥ (R *ᵥ y)) ^ 2 := by
  let X := twoDirections x y
  let C := Xᵀ * (R * X)
  change C.rank ≤ 1 at hC
  by_contra h
  have hDet : C.det ≠ 0 := by
    rw [det_fin_two]
    change (x ⬝ᵥ (R *ᵥ x)) * (y ⬝ᵥ (R *ᵥ y)) -
      (x ⬝ᵥ (R *ᵥ y)) * (y ⬝ᵥ (R *ᵥ x)) ≠ 0
    rw [gram_pair_comm R hSym y x, ← pow_two]
    exact sub_ne_zero.mpr h
  have hUnit : IsUnit C := (isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hDet)
  rw [rank_of_isUnit C hUnit, Fintype.card_fin] at hC
  omega

private theorem gram_diagonal_relation_of_rank_one_pair {O : Type*} [Fintype O]
    (R : Matrix O O K) (hSym : Rᵀ = R) (x y z : O → K)
    (hDet : (x ⬝ᵥ (R *ᵥ x)) * (y ⬝ᵥ (R *ᵥ y)) = (x ⬝ᵥ (R *ᵥ y)) ^ 2)
    (hNull : R *ᵥ (x + y + z) = 0) :
    ((z ⬝ᵥ (R *ᵥ z)) - (x ⬝ᵥ (R *ᵥ x)) - (y ⬝ᵥ (R *ᵥ y))) ^ 2 =
      4 * (x ⬝ᵥ (R *ᵥ x)) * (y ⬝ᵥ (R *ᵥ y)) := by
  have hSum : R *ᵥ (x + y) = -(R *ᵥ z) := by
    rw [mulVec_add] at hNull
    exact add_eq_zero_iff_eq_neg.mp hNull
  have hEq : z ⬝ᵥ (R *ᵥ z) = (x + y) ⬝ᵥ (R *ᵥ (x + y)) := by
    calc
      _ = -(z ⬝ᵥ (R *ᵥ (x + y))) := by rw [hSum, dotProduct_neg, neg_neg]
      _ = -( (x + y) ⬝ᵥ (R *ᵥ z)) := by
        rw [← gram_pair_comm R hSym (x + y) z]
      _ = _ := by rw [hSum, dotProduct_neg]
  rw [hEq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, gram_pair_comm R hSym y x]
  linear_combination -4 * hDet

/-- Three diagonal measurements detect a failure of rank one
whenever the three families sum to zero in the residual. -/
theorem gram_diagonal_relation_of_rank_le_one {O : Type*} [Fintype O]
    (R : Matrix O O K) (hSym : Rᵀ = R) (hRank : R.rank ≤ 1) (x y z : O → K)
    (hNull : R *ᵥ (x + y + z) = 0) :
    ((z ⬝ᵥ (R *ᵥ z)) - (x ⬝ᵥ (R *ᵥ x)) - (y ⬝ᵥ (R *ᵥ y))) ^ 2 =
      4 * (x ⬝ᵥ (R *ᵥ x)) * (y ⬝ᵥ (R *ᵥ y)) :=
  gram_diagonal_relation_of_rank_one_pair R hSym x y z
    (gram_pair_det_of_rank_le_one R hSym x y
      ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans hRank))) hNull

/-- The three windows' diagonal tests use only two block indicators
and the completed indicator from the third window. They apply
when the block Gram alone has rank at most one. -/
theorem residual_diagonal_relation_of_small_block_gram
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R)
    (hFan : R * (fanIncidence G z)ᵀ = 0) (hRank : (pairBlockGram G hG z R).rank ≤ 1)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 7) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let q := pairBlockIndicator G hG z
    let u := q i a
    let v := q j a
    let w := q k a + ∑ b ∈ F, q a b
    ((w ⬝ᵥ (R *ᵥ w)) - (u ⬝ᵥ (R *ᵥ u)) - (v ⬝ᵥ (R *ᵥ v))) ^ 2 =
      4 * (u ⬝ᵥ (R *ᵥ u)) * (v ⬝ᵥ (R *ᵥ v)) := by
  dsimp only
  apply gram_diagonal_relation_of_rank_one_pair R hSym
  · apply gram_pair_det_of_rank_le_one R hSym
    let f : Fin 2 → Fin 7 × Fin 7 := ![(i, a), (j, a)]
    have hf : twoDirections (pairBlockIndicator G hG z i a) (pairBlockIndicator G hG z j a) =
        (pairBlockMatrix G hG z).submatrix id f := by
      ext v b
      fin_cases b <;> rfl
    rw [hf, pairBlockGram_submatrix G hG z R f]
    exact (rank_submatrix_le _ _ _).trans hRank
  rw [pairBlockIndicator_comm G hG z i a, pairBlockIndicator_comm G hG z j a,
    pairBlockIndicator_comm G hG z k a, ← add_assoc,
    ← pairBlockIndicator_split_star G hG z i j k a hij hik hjk,
    pairBlockIndicator_star G hG z, mulVec_mulVec, hFan, zero_mulVec]

/-- The same diagonal test with a bound on the whole residual. -/
theorem residual_diagonal_relation_for_three_blocks
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R)
    (hFan : R * (fanIncidence G z)ᵀ = 0) (hRank : R.rank ≤ 1)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 7) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let q := pairBlockIndicator G hG z
    let u := q i a
    let v := q j a
    let w := q k a + ∑ b ∈ F, q a b
    ((w ⬝ᵥ (R *ᵥ w)) - (u ⬝ᵥ (R *ᵥ u)) - (v ⬝ᵥ (R *ᵥ v))) ^ 2 =
      4 * (u ⬝ᵥ (R *ᵥ u)) * (v ⬝ᵥ (R *ᵥ v)) :=
  residual_diagonal_relation_of_small_block_gram G hG z R hSym hFan
    ((pairBlockGram_rank_le G hG z R).trans hRank) i j k hij hik hjk a

/-- Modulo the fan relations, the blocks visible in two of the
original windows already span all the block indicators. -/
theorem pairBlockIndicator_mem_two_window_spans_sup_ker
    (R : Matrix (Outer G z) (Outer G z) K) (hFan : R * (fanIncidence G z)ᵀ = 0)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : Fin 7) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    pairBlockIndicator G hG z a b ∈
      blockIndicatorSpan G hG z (insert i F) ⊔ blockIndicatorSpan G hG z (insert j F) ⊔ R.mulVecLin.ker := by
  intro F
  let L₁ := blockIndicatorSpan G hG z (insert i F)
  let L₂ := blockIndicatorSpan G hG z (insert j F)
  let P := L₁ ⊔ L₂ ⊔ R.mulVecLin.ker
  let q := pairBlockIndicator G hG z
  have hl₁ : L₁ ≤ P := le_sup_left.trans (show L₁ ⊔ L₂ ≤ P from le_sup_left)
  have hl₂ : L₂ ≤ P := le_sup_right.trans (show L₁ ⊔ L₂ ≤ P from le_sup_left)
  have hComm (u v : Fin 7) : q u v = q v u := pairBlockIndicator_comm G hG z u v
  have hSelf (u : Fin 7) : q u u = 0 := pairBlockIndicator_self G hG z u
  have hStar (u : Fin 7) : (∑ v : Fin 7, q u v) ∈ P := by
    apply (show R.mulVecLin.ker ≤ P from le_sup_right)
    apply LinearMap.mem_ker.mpr
    change R *ᵥ (∑ v : Fin 7, q u v) = 0
    rw [pairBlockIndicator_star G hG z, mulVec_mulVec, hFan, zero_mulVec]
  have hSplit (u : Fin 7) : (∑ v : Fin 7, q u v) = q u i + q u j + q u k + ∑ v ∈ F, q u v :=
    pairBlockIndicator_split_star G hG z i j k u hij hik hjk
  have hKnown (u : Fin 7) (hu : u ∈ F) (v : Fin 7) : q u v ∈ P := by
    by_cases hv : v ∈ F
    · exact hl₁ (pair_mem_blockIndicatorSpan G hG z (mem_insert_of_mem hu) (mem_insert_of_mem hv))
    have hUi : q u i ∈ P :=
      hl₁ (pair_mem_blockIndicatorSpan G hG z (mem_insert_of_mem hu) (mem_insert_self _ _))
    have hUj : q u j ∈ P :=
      hl₂ (pair_mem_blockIndicatorSpan G hG z (mem_insert_of_mem hu) (mem_insert_self _ _))
    have hv' : v = i ∨ v = j ∨ v = k := by
      simp only [F, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hv
      tauto
    rcases hv' with hv' | hv' | hv'
    · exact hv'.symm ▸ hUi
    · exact hv'.symm ▸ hUj
    · rw [hv']
      let c := ∑ v ∈ F, q u v
      have hc : c ∈ P := P.sum_mem fun v hv =>
        hl₁ (pair_mem_blockIndicatorSpan G hG z (mem_insert_of_mem hu) (mem_insert_of_mem hv))
      have hsum : q u i + q u j + q u k + c ∈ P := hSplit u ▸ hStar u
      have hd := P.sub_mem hsum (P.add_mem (P.add_mem hUi hUj) hc)
      rwa [show q u i + q u j + q u k + c - (q u i + q u j + c) = q u k by abel] at hd
  have hThree (u : Fin 7) : q u i + q u j + q u k ∈ P := by
    let c := ∑ v ∈ F, q u v
    have hc : c ∈ P := P.sum_mem fun v hv => hComm v u ▸ hKnown v hv u
    have hsum : q u i + q u j + q u k + c ∈ P := hSplit u ▸ hStar u
    have hd := P.sub_mem hsum hc
    rwa [add_sub_cancel_right] at hd
  have hI : q i j + q i k ∈ P := by simpa only [hSelf i, zero_add] using hThree i
  have hJ : q i j + q j k ∈ P := by simpa only [hSelf j, add_zero, hComm j i] using hThree j
  have hK : q i k + q j k ∈ P := by simpa only [hSelf k, add_zero, hComm k i, hComm k j] using hThree k
  have h2 := P.sub_mem (P.add_mem hI hJ) hK
  rw [show (q i j + q i k) + (q i j + q j k) - (q i k + q j k) = (2 : K) • q i j by
    rw [two_smul]
    abel] at h2
  have hIj := P.smul_mem (4 : K) h2
  rw [smul_smul, show (4 : K) * 2 = 1 by decide, one_smul] at hIj
  have hIk : q i k ∈ P := by
    have h := P.sub_mem hI hIj
    rwa [add_sub_cancel_left] at h
  have hJk : q j k ∈ P := by
    have h := P.sub_mem hJ hIj
    rwa [add_sub_cancel_left] at h
  change q a b ∈ P
  by_cases ha : a ∈ F
  · exact hKnown a ha b
  by_cases hb : b ∈ F
  · exact hComm b a ▸ hKnown b hb a
  have ha' : a = i ∨ a = j ∨ a = k := by
    simp only [F, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at ha
    tauto
  have hb' : b = i ∨ b = j ∨ b = k := by
    simp only [F, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hb
    tauto
  rcases ha' with hai | haj | hak
  · rcases hb' with hbi | hbj | hbk
    · rw [hai, hbi, hSelf]
      exact P.zero_mem
    · rw [hai, hbj]
      exact hIj
    · rw [hai, hbk]
      exact hIk
  · rcases hb' with hbi | hbj | hbk
    · rw [haj, hbi, hComm j i]
      exact hIj
    · rw [haj, hbj, hSelf]
      exact P.zero_mem
    · rw [haj, hbk]
      exact hJk
  · rcases hb' with hbi | hbj | hbk
    · rw [hak, hbi, hComm k i]
      exact hIk
    · rw [hak, hbj, hComm k j]
      exact hJk
    · rw [hak, hbk, hSelf]
      exact P.zero_mem

/-- Agreement on the three restrictions implies agreement on every
block when the Gram of the block indicators has rank at most three. -/
theorem residual_zero_on_all_blocks_of_small_block_gram
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R)
    (hFan : R * (fanIncidence G z)ᵀ = 0) (hRank : (pairBlockGram G hG z R).rank ≤ 3)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    residual_zero_on_blocks G hG z R (insert i F) →
    residual_zero_on_blocks G hG z R (insert j F) →
    residual_zero_on_blocks G hG z R (insert k F) →
    residual_zero_on_blocks G hG z R univ := by
  dsimp only
  intro hi hj hk
  let F := (univ : Finset (Fin 7)) \ {i, j, k}
  let L₁ := blockIndicatorSpan G hG z (insert i F)
  let L₂ := blockIndicatorSpan G hG z (insert j F)
  let q := pairBlockIndicator G hG z
  have hArm := residual_cross_eq_zero_of_three_block_restrictions G hG z R hSym hFan hRank
    i j k hij hik hjk hi hj hk
  have hCore₁ : blockIndicatorSpan G hG z F ≤ L₁ := blockIndicatorSpan_mono G hG z (subset_insert _ _)
  have hCore₂ : blockIndicatorSpan G hG z F ≤ L₂ := blockIndicatorSpan_mono G hG z (subset_insert _ _)
  have hCross (x : Outer G z → K) (hx : x ∈ L₁) (y : Outer G z → K) (hy : y ∈ L₂) :
      x ⬝ᵥ (R *ᵥ y) = 0 := by
    apply gram_pair_zero_on_spans R hSym _ hx hy
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    have hab := pair_in_common_span_or_arm G hG z F i ha hb
    rcases hab with hab | ⟨s, hs, he⟩
    · exact hj _ (hCore₂ hab) _ (pair_mem_blockIndicatorSpan G hG z hc hd)
    have hcd := pair_in_common_span_or_arm G hG z F j hc hd
    rcases hcd with hcd | ⟨t, ht, hf⟩
    · exact hi _ (pair_mem_blockIndicatorSpan G hG z ha hb) _ (hCore₁ hcd)
    rw [he, hf]
    exact hArm s hs t ht
  have hSup (x : Outer G z → K) (hx : x ∈ L₁ ⊔ L₂) (y : Outer G z → K) (hy : y ∈ L₁ ⊔ L₂) :
      x ⬝ᵥ (R *ᵥ y) = 0 := by
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    have hRev : x₂ ⬝ᵥ (R *ᵥ y₁) = 0 := (gram_pair_comm R hSym x₂ y₁).trans (hCross y₁ hy₁ x₂ hx₂)
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hi _ hx₁ _ hy₁, hj _ hx₂ _ hy₂,
      hCross x₁ hx₁ y₂ hy₂, hRev, add_zero]
  have hPair (a b c d : Fin 7) : q a b ⬝ᵥ (R *ᵥ q c d) = 0 := by
    have ha := pairBlockIndicator_mem_two_window_spans_sup_ker G hG z R hFan i j k hij hik hjk a b
    have hc := pairBlockIndicator_mem_two_window_spans_sup_ker G hG z R hFan i j k hij hik hjk c d
    change q a b ∈ L₁ ⊔ L₂ ⊔ R.mulVecLin.ker at ha
    change q c d ∈ L₁ ⊔ L₂ ⊔ R.mulVecLin.ker at hc
    obtain ⟨u, hu, u', hu', he⟩ := Submodule.mem_sup.mp ha
    obtain ⟨v, hv, v', hv', hf⟩ := Submodule.mem_sup.mp hc
    have hu0 : R *ᵥ u' = 0 := LinearMap.mem_ker.mp hu'
    have hv0 : R *ᵥ v' = 0 := LinearMap.mem_ker.mp hv'
    rw [← he, ← hf, mulVec_add, hv0, add_zero, add_dotProduct, hSup u hu v hv,
      gram_pair_comm R hSym u' v, hu0, dotProduct_zero, add_zero]
  intro x hx y hy
  apply gram_pair_zero_on_spans R hSym _ hx hy
  rintro _ ⟨a, _, b, _, rfl⟩ _ ⟨c, _, d, _, rfl⟩
  exact hPair a b c d

/-- Agreement on the three restrictions implies agreement on every
block when the full residual rank is at most three. -/
theorem residual_zero_on_all_blocks_of_three_windows
    (R : Matrix (Outer G z) (Outer G z) K) (hSym : Rᵀ = R)
    (hFan : R * (fanIncidence G z)ᵀ = 0) (hRank : R.rank ≤ 3)
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    residual_zero_on_blocks G hG z R (insert i F) →
    residual_zero_on_blocks G hG z R (insert j F) →
    residual_zero_on_blocks G hG z R (insert k F) →
    residual_zero_on_blocks G hG z R univ :=
  residual_zero_on_all_blocks_of_small_block_gram G hG z R hSym hFan
    ((pairBlockGram_rank_le G hG z R).trans hRank) i j k hij hik hjk

include hG in
/-- Elimination of at least nineteen Schur directions from a common
exterior leaves fewer than four ranks at global rank thirty-six.
A hidden cross discrepancy between the three families rules it out. -/
theorem seidel_rank_ge_from_three_window_cross
    {I J : Type*} [Fintype I] [Fintype J]
    (j : J → Outer G z) (S : Matrix J (Outer G z) K) (X Y Z : Matrix (Outer G z) I K)
    (hSolve : (exteriorSchur G z).submatrix j j * S = (exteriorSchur G z).submatrix j id)
    (R : Matrix (Outer G z) (Outer G z) K)
    (hR : R = exteriorSchur G z - Sᵀ * (exteriorSchur G z).submatrix j id)
    (hX : Xᵀ * (R * X) = 0) (hY : Yᵀ * (R * Y) = 0) (hZ : Zᵀ * (R * Z) = 0)
    (hSum : R * (X + Y + Z) = 0) (hCross : Xᵀ * (R * Y) ≠ 0) :
    18 + ((exteriorSchur G z).submatrix j j).rank ≤ (seidel G).rank := by
  let H := exteriorSchur G z
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have hRS : Rᵀ = R := by
    rw [hR]
    exact principal_residual_symmetric H hSym j S hSolve
  have hRank := rank_ge_four_of_three_isotropic_restrictions R hRS X Y Z hX hY hZ hSum hCross
  have hBound := principal_residual_rank_budget H hSym j S hSolve
  rw [← hR] at hBound
  have hSplit : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  change 18 + (H.submatrix j j).rank ≤ (seidel G).rank
  omega

/-- A common exterior of three windows already tests the entire
block Gram at Seidel rank at most thirty-six if the chosen system
has rank at least nineteen and all three restrictions match. -/
theorem all_block_grams_from_common_exterior_at_rank36
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {J : Type*} [Fintype J] (common : J → ↥(disjointExterior G z hG {i, j, k}))
    (X : Matrix J (Outer G z) K) (hRank : (seidel G).rank ≤ 36) :
    let H := exteriorSchur G z
    let f := fun a => (common a).val
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let R := H - Xᵀ * H.submatrix f id
    19 ≤ (H.submatrix f f).rank →
    H.submatrix f f * X = H.submatrix f id →
    residual_zero_on_blocks G hG z R (insert i F) →
    residual_zero_on_blocks G hG z R (insert j F) →
    residual_zero_on_blocks G hG z R (insert k F) →
    residual_zero_on_blocks G hG z R univ := by
  dsimp only
  intro hSize hSolve
  let H := exteriorSchur G z
  let f := fun a => (common a).val
  let R := H - Xᵀ * H.submatrix f id
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have hResidualSym : Rᵀ = R := principal_residual_symmetric H hSym f X hSolve
  have hFan : R * (fanIncidence G z)ᵀ = 0 := principal_residual_annihilates H f X _
    (exteriorSchur_mul_fanIncidence_transpose G z hG)
  have hBound : (H.submatrix f f).rank + R.rank ≤ H.rank := principal_residual_rank_budget H hSym f X hSolve
  have hExterior : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  have hResidual : R.rank ≤ 3 := by
    change 19 ≤ (H.submatrix f f).rank at hSize
    omega
  exact residual_zero_on_all_blocks_of_three_windows G hG z R hResidualSym hFan hResidual
    i j k hij hik hjk

/-- A common system of rank at least twenty-one leaves only a
rank-one residual at Seidel rank thirty-six. Its diagonal values
in the three windows satisfy a quadratic relation. -/
theorem residual_diagonal_relation_from_common_exterior_at_rank36
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {J : Type*} [Fintype J] (common : J → ↥(disjointExterior G z hG {i, j, k}))
    (X : Matrix J (Outer G z) K) (hRank : (seidel G).rank ≤ 36)
    (a : ↥((univ : Finset (Fin 7)) \ {i, j, k})) :
    let H := exteriorSchur G z
    let f := fun b => (common b).val
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let R := H - Xᵀ * H.submatrix f id
    let q := pairBlockIndicator G hG z
    let u := q i a.val
    let v := q j a.val
    let w := q k a.val + ∑ b ∈ F, q a.val b
    21 ≤ (H.submatrix f f).rank →
    H.submatrix f f * X = H.submatrix f id →
    ((w ⬝ᵥ (R *ᵥ w)) - (u ⬝ᵥ (R *ᵥ u)) - (v ⬝ᵥ (R *ᵥ v))) ^ 2 =
      4 * (u ⬝ᵥ (R *ᵥ u)) * (v ⬝ᵥ (R *ᵥ v)) := by
  dsimp only
  intro hSize hSolve
  let H := exteriorSchur G z
  let f := fun b => (common b).val
  let R := H - Xᵀ * H.submatrix f id
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have hResidualSym : Rᵀ = R := principal_residual_symmetric H hSym f X hSolve
  have hFan : R * (fanIncidence G z)ᵀ = 0 := principal_residual_annihilates H f X _
    (exteriorSchur_mul_fanIncidence_transpose G z hG)
  have hBound : (H.submatrix f f).rank + R.rank ≤ H.rank := principal_residual_rank_budget H hSym f X hSolve
  have hExterior : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  have hResidual : R.rank ≤ 1 := by
    change 21 ≤ (H.submatrix f f).rank at hSize
    omega
  exact residual_diagonal_relation_for_three_blocks G hG z R hResidualSym hFan hResidual i j k hij hik hjk a.val

end

end FloodAsymmetryThreeWindowGrams

end

namespace FloodAsymmetryContactSums

open Finset Matrix FloodGraphFoundation FloodAsymmetryRootFrame FloodAsymmetryRootCount
  FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles FloodAsymmetryOppositeCut
  FloodAsymmetrySharedTriangles
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V) (I : Finset (Fin 7))

abbrev Active (I : Finset (Fin 7)) := ↥(univ \ I) × Bool
abbrev Omitted (I : Finset (Fin 7)) := I × Bool
abbrev Common := ↥(disjointExterior G z hG I)
abbrev Opposite := ↥(disjointExterior G z hG (univ \ I))

private abbrev activeLeaf := selectedLabel G hG z (univ \ I)
private abbrev omittedLeaf := selectedLabel G hG z I

private theorem active_ne_omitted (a : Active I) (b : Omitted I) :
    activeLeaf G hG z I a ≠ omittedLeaf G hG z I b := by
  intro he
  have h := congrArg (fanGroup G z hG) he
  change fanGroup G z hG (selectedLabel _ _ _ _ a) =
    fanGroup G z hG (selectedLabel _ _ _ _ b) at h
  simp only [fanGroup_selectedLabel] at h
  exact (mem_sdiff.mp a.1.property).2 (h ▸ b.1.property)

/-- The mixed exterior vertex indexed by one active leaf and one omitted leaf. -/
def mixed (a : Active I) (b : Omitted I) : Outer G z :=
  ((blockCoords G z hG a.1.val b.1.val
    (fun he => (mem_sdiff.mp a.1.property).2 (he ▸ b.1.property))) (a.2, b.2)).val

private theorem mixed_labels (a : Active I) (b : Omitted I) :
    labelsAt G z (mixed G hG z I a b).val =
      {activeLeaf G hG z I a, omittedLeaf G hG z I b} :=
  labelsAt_blockCoords G z hG _ _ _ _

theorem mixed_adj_active (a : Active I) (b : Omitted I) :
    G.Adj (mixed G hG z I a b).val (selectedLabel G hG z (univ \ I) a).val := by
  apply (mem_labelsAt G z _ _).mp
  rw [mixed_labels]
  exact mem_insert_self _ _

theorem mixed_labelGroups (a : Active I) (b : Omitted I) :
    labelGroups G z hG (mixed G hG z I a b) = {a.1.val, b.1.val} := by
  simp only [labelGroups, mixed_labels, Finset.image_insert, Finset.image_singleton,
    activeLeaf, omittedLeaf, fanGroup_selectedLabel]

private theorem common_label {w : Common G hG z I} {a : Fan G z}
    (ha : a ∈ labelsAt G z w.val.val) : fanGroup G z hG a ∉ I :=
  disjoint_left.mp (mem_filter.mp w.property).2 (mem_image_of_mem _ ha)

private theorem opposite_label {q : Opposite G hG z I} {a : Fan G z}
    (ha : a ∈ labelsAt G z q.val.val) : fanGroup G z hG a ∈ I :=
  groups_subset_of_mem_opposite G hG z I q.property (mem_image_of_mem _ ha)

theorem mixed_injective :
    Function.Injective (fun p : Active I × Omitted I => mixed G hG z I p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hl := congrArg (fun w : Outer G z => labelsAt G z w.val) he
  change labelsAt G z (mixed G hG z I a b).val = labelsAt G z (mixed G hG z I c d).val at hl
  rw [mixed_labels, mixed_labels] at hl
  have ha := hl ▸ (mem_insert_self (activeLeaf G hG z I a) {omittedLeaf G hG z I b})
  have hb : omittedLeaf G hG z I b ∈ ({activeLeaf G hG z I c, omittedLeaf G hG z I d} : Finset _) := by
    rw [← hl]
    simp
  simp only [mem_insert, mem_singleton] at ha hb
  exact Prod.ext (selectedLabel_injective G hG z _ (ha.resolve_right (active_ne_omitted G hG z I a d)))
    (selectedLabel_injective G hG z _ (hb.resolve_left (Ne.symm (active_ne_omitted G hG z I c b))))

theorem common_ne_mixed (s : Common G hG z I) (a : Active I) (b : Omitted I) :
    s.val ≠ mixed G hG z I a b := by
  intro he
  have hb : omittedLeaf G hG z I b ∈ labelsAt G z s.val.val := by rw [he, mixed_labels]; simp
  exact common_label G hG z I (w := s) hb (by simpa only [omittedLeaf, fanGroup_selectedLabel] using b.1.property)

private theorem opposite_ne_mixed (q : Opposite G hG z I) (a : Active I) (b : Omitted I) :
    q.val ≠ mixed G hG z I a b := by
  intro he
  have ha : activeLeaf G hG z I a ∈ labelsAt G z q.val.val := by rw [he, mixed_labels]; simp
  have h := opposite_label G hG z I (q := q) ha
  exact (mem_sdiff.mp a.1.property).2 (by simpa only [activeLeaf, fanGroup_selectedLabel] using h)

private theorem common_ne_opposite (s : Common G hG z I) (q : Opposite G hG z I) : s.val ≠ q.val := by
  intro he
  obtain ⟨a,ha⟩ := card_pos.mp ((card_labelsAt G z hG s.val).symm ▸ (by decide : 0 < 2))
  exact common_label G hG z I (w := s) ha (opposite_label G hG z I (q := q) (he ▸ ha))

theorem region_sizes (hI : I.card = 3) :
    Fintype.card (Common G hG z I) = 24 ∧ Fintype.card (Active I) = 8 ∧
      Fintype.card (Omitted I) = 6 ∧ Fintype.card (Opposite G hG z I) = 12 := by
  have hc : (univ \ I).card = 4 := by simp [card_sdiff_of_subset (subset_univ I), hI]
  norm_num [Common, Opposite, Active, Omitted, Fintype.card_prod, card_disjointExterior_eq, hI, hc, Nat.choose_two_right]

private def exteriorParts (hI : I.card = 3) :
    (Common G hG z I ⊕ ((Active I × Omitted I) ⊕ Opposite G hG z I)) ≃ Outer G z := by
  let f := Sum.elim (Subtype.val : Common G hG z I → Outer G z)
    (Sum.elim (fun p : Active I × Omitted I => mixed G hG z I p.1 p.2) (Subtype.val : Opposite G hG z I → Outer G z))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · refine Subtype.val_injective.sumElim ((mixed_injective G hG z I).sumElim Subtype.val_injective
      (fun p q => Ne.symm (opposite_ne_mixed G hG z I q p.1 p.2))) ?_
    intro s t
    cases t with
    | inl p => exact common_ne_mixed G hG z I s p.1 p.2
    | inr q => exact common_ne_opposite G hG z I s q
  · obtain ⟨hs,ha,hb,hq⟩ := region_sizes G hG z I hI
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, hs, ha, hb, hq,
      Fintype.card_coe, exterior_card G z hG]

private theorem sum_exterior_parts {R : Type*} [AddCommMonoid R] (hI : I.card = 3)
    (f : Outer G z → R) :
    (∑ w, f w) = (∑ s : Common G hG z I, f s.val) +
      ((∑ a : Active I, ∑ b : Omitted I, f (mixed G hG z I a b)) +
        ∑ q : Opposite G hG z I, f q.val) := by
  rw [← Equiv.sum_comp (exteriorParts G hG z I hI) f, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private theorem sum_vertices {R : Type*} [AddCommMonoid R] (f : V → R) :
    (∑ v, f v) = f z + (∑ a : Fan G z, f a.val) + ∑ y : Outer G z, f y.val := by
  have h := Finset.sum_sdiff (f := f) (subset_univ (insert z (G.neighborFinset z)))
  rw [Finset.sum_coe_sort (G.neighborFinset z), Finset.sum_coe_sort (exterior G z)]
  rw [← exterior, sum_insert (G.notMem_neighborFinset_self z)] at h
  exact (add_comm _ _).trans h |>.symm

private def fanParts (hI : I.card = 3) : (Active I ⊕ Omitted I) ≃ Fan G z := by
  let f := Sum.elim (activeLeaf G hG z I) (omittedLeaf G hG z I)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨
    (selectedLabel_injective G hG z _).sumElim (selectedLabel_injective G hG z _)
      (active_ne_omitted G hG z I), ?_⟩)
  obtain ⟨_,ha,hb,_⟩ := region_sizes G hG z I hI
  rw [Fintype.card_sum, ha, hb, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hG.regular z]

private theorem sum_fan_parts {R : Type*} [AddCommMonoid R] (hI : I.card = 3) (f : Fan G z → R) :
    (∑ t, f t) = (∑ a : Active I, f (activeLeaf G hG z I a)) +
      ∑ b : Omitted I, f (omittedLeaf G hG z I b) := by
  rw [← Equiv.sum_comp (fanParts G hG z I hI) f, Fintype.sum_sum_type]
  rfl

variable (R : Type*) [CommRing R]

/-- Internal adjacency on the common sites and the eight active incidence rows. -/
def internal : Matrix (Common G hG z I) (Common G hG z I) R :=
  (G.adjMatrix R).submatrix (fun w => w.val.val) (fun w => w.val.val)

def incidence : Matrix (Active I) (Common G hG z I) R :=
  (G.adjMatrix R).submatrix (fun a => (activeLeaf G hG z I a).val) (fun w => w.val.val)

/-- All sixty unknown contact rows, in their geometric partition. -/
def contacts : Matrix ((Active I × Omitted I) ⊕ Opposite G hG z I) (Common G hG z I) R :=
  (G.adjMatrix R).submatrix
    (Sum.elim (fun p => (mixed G hG z I p.1 p.2).val) (fun q => q.val.val)) (fun s => s.val.val)

private theorem root_zero (w : Outer G z) : G.adjMatrix R z w.val = 0 := by
  simp [SimpleGraph.adjMatrix_apply, ((mem_exterior G).mp w.property).2]

private theorem omitted_common_zero (b : Omitted I) (s : Common G hG z I) :
    G.adjMatrix R (omittedLeaf G hG z I b).val s.val.val = 0 := by
  have h : ¬ G.Adj (omittedLeaf G hG z I b).val s.val.val := by
    intro e
    exact common_label G hG z I (w := s) ((mem_labelsAt G z _ _).mpr e.symm)
      (by simpa only [omittedLeaf, fanGroup_selectedLabel] using b.1.property)
  simp [SimpleGraph.adjMatrix_apply, h]

private theorem active_opposite_zero (a : Active I) (q : Opposite G hG z I) :
    G.adjMatrix R (activeLeaf G hG z I a).val q.val.val = 0 := by
  have h : ¬ G.Adj (activeLeaf G hG z I a).val q.val.val := by
    intro e
    have hm := opposite_label G hG z I (q := q) ((mem_labelsAt G z _ _).mpr e.symm)
    exact (mem_sdiff.mp a.1.property).2 (by simpa only [activeLeaf, fanGroup_selectedLabel] using hm)
  simp [SimpleGraph.adjMatrix_apply, h]

private theorem active_mixed_entry (a c : Active I) (b : Omitted I) :
    G.adjMatrix R (activeLeaf G hG z I a).val (mixed G hG z I c b).val = if a = c then 1 else 0 := by
  have h : G.Adj (activeLeaf G hG z I a).val (mixed G hG z I c b).val ↔ a = c := by
    rw [G.adj_comm, ← mem_labelsAt, mixed_labels, mem_insert, mem_singleton]
    exact ⟨fun e => selectedLabel_injective G hG z _ (e.resolve_right (active_ne_omitted G hG z I a b)),
      fun e => Or.inl (congrArg _ e)⟩
  simp only [SimpleGraph.adjMatrix_apply, h]

private theorem fan_leaf_walk (a : Active I) (s : Common G hG z I) :
    (∑ t : Fan G z, G.adjMatrix R (activeLeaf G hG z I a).val t.val * G.adjMatrix R t.val s.val.val) =
      incidence G hG z I R (partner a) s := by
  let u := activeLeaf G hG z I a
  change (∑ t : Fan G z, G.adjMatrix R u.val t.val * G.adjMatrix R t.val s.val.val) = _
  have h : (fanPairing G hG z).partner u = activeLeaf G hG z I (partner a) :=
    fanCoords_partner G hG z a.1.val a.2
  simp_rw [SimpleGraph.adjMatrix_apply, fanPairing_adj G hG z u, ite_mul, one_mul, zero_mul]
  simp [h, incidence, SimpleGraph.adjMatrix_apply]

/-- The aggregate mixed rows, calculated using only the common adjacency and fan labels. -/
def mixedMargin (a : Active I) (s : Common G hG z I) : R :=
  2 - incidence G hG z I R a s - incidence G hG z I R (partner a) s -
    (incidence G hG z I R * internal G hG z I R) a s

theorem mixed_contact_sum (hI : I.card = 3) (a : Active I) (s : Common G hG z I) :
    (∑ b : Omitted I, contacts G hG z I R (.inl (a,b)) s) = mixedMargin G hG z I R a s := by
  let u := activeLeaf G hG z I a
  let A := G.adjMatrix R
  have hne : u.val ≠ s.val.val := fun he =>
    ((mem_exterior G).mp s.val.property).2 (he ▸ fan_adj G u)
  have h := congrFun (congrFun (adjacency_equation G R hG) u.val) s.val.val
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hne, mul_zero, of_apply, mul_one, zero_add] at h
  rw [sum_vertices G z, root_zero G z R s.val, mul_zero, zero_add,
    fan_leaf_walk G hG z I R a s, sum_exterior_parts G hG z I hI] at h
  have hMix : (∑ c : Active I, ∑ b : Omitted I,
      A u.val (mixed G hG z I c b).val * A (mixed G hG z I c b).val s.val.val) =
      ∑ b : Omitted I, contacts G hG z I R (.inl (a,b)) s := by
    rw [Finset.sum_eq_single a]
    · simp only [u, A, active_mixed_entry, if_true, one_mul]
      rfl
    · intro c _ hc
      simp only [u, A, active_mixed_entry, if_neg (Ne.symm hc), zero_mul, Finset.sum_const_zero]
    · simp
  have hQ : (∑ q : Opposite G hG z I, A u.val q.val.val * A q.val.val s.val.val) = 0 := by
    simp only [u, A, active_opposite_zero, zero_mul, Finset.sum_const_zero]
  rw [hMix, hQ, add_zero] at h
  change incidence G hG z I R (partner a) s + ((incidence G hG z I R * internal G hG z I R) a s +
      (∑ b : Omitted I, contacts G hG z I R (.inl (a,b)) s)) + incidence G hG z I R a s = 2 at h
  unfold mixedMargin
  linear_combination h

include hG in
private theorem fan_column_two (w : Outer G z) :
    (∑ t : Fan G z, G.adjMatrix R t.val w.val) = 2 := by
  have h := card_labelsAt G z hG w
  simp only [labelsAt] at h
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm _ w.val, Finset.sum_boole, h, Nat.cast_ofNat]

theorem incidence_column_sum (hI : I.card = 3) (s : Common G hG z I) :
    (∑ a, incidence G hG z I R a s) = 2 := by
  have h := fan_column_two G hG z R s.val
  rw [sum_fan_parts G hG z I hI] at h
  have hZero : (∑ b : Omitted I, G.adjMatrix R (omittedLeaf G hG z I b).val s.val.val) = 0 :=
    Finset.sum_eq_zero (fun b _ => omitted_common_zero G hG z I R b s)
  rw [hZero, add_zero] at h
  exact h

private theorem sum_mixed_margins (hI : I.card = 3) (s : Common G hG z I) :
    (∑ a : Active I, mixedMargin G hG z I R a s) = 12 - 2 * ∑ t, internal G hG z I R t s := by
  let B := incidence G hG z I R
  let D := internal G hG z I R
  have hB := incidence_column_sum G hG z I R hI
  let flip : Equiv.Perm (Active I) := ⟨partner, partner, partner_partner, partner_partner⟩
  have hp : (∑ a : Active I, B (partner a) s) = ∑ a, B a s := Equiv.sum_comp flip (fun a => B a s)
  have hBD : (∑ a, (B * D) a s) = 2 * ∑ t, D t s := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, show ∀ t, (∑ a, B a t) = 2 from hB, ← Finset.mul_sum]
  have hcard := (region_sizes G hG z I hI).2.1
  change (∑ a : Active I, (2 - B a s - B (partner a) s - (B * D) a s)) = 12 - 2 * ∑ t, D t s
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hp, hBD,
    show (∑ a, B a s) = 2 from hB s]
  ring

/-- The ninth margin is the degree in the induced common graph, over every coefficient ring. -/
theorem opposite_contact_sum (hI : I.card = 3) (s : Common G hG z I) :
    (∑ q : Opposite G hG z I, contacts G hG z I R (.inr q) s) = ∑ t, internal G hG z I R t s := by
  let A := G.adjMatrix R
  have hReg : (∑ v : V, A v s.val.val) = 14 := by
    have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := R) (a := 1) hG.regular (v := s.val.val)
    simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, Nat.cast_ofNat] at h
    have hsym (v : V) : A v s.val.val = A s.val.val v :=
      congrFun (congrFun (show Aᵀ = A from G.transpose_adjMatrix) s.val.val) v
    simpa only [hsym] using (show (∑ v, A s.val.val v) = 14 from h)
  dsimp only [A] at hReg
  rw [sum_vertices G z, root_zero G z R s.val, zero_add, fan_column_two G hG z R s.val,
    sum_exterior_parts G hG z I hI] at hReg
  change 2 + ((∑ t, internal G hG z I R t s) +
    ((∑ a, ∑ b, contacts G hG z I R (.inl (a,b)) s) +
      ∑ q, contacts G hG z I R (.inr q) s)) = 14 at hReg
  simp_rw [mixed_contact_sum G hG z I R hI] at hReg
  rw [sum_mixed_margins G hG z I R hI] at hReg
  linear_combination hReg

set_option maxHeartbeats 800000 in
/-- The Gram of the sixty contacts is determined by the common graph and its labels. -/
theorem contact_gram (hI : I.card = 3) :
    let D := internal G hG z I R
    let B := incidence G hG z I R
    let X := contacts G hG z I R
    Xᵀ * X = (12 : R) • 1 + of (fun _ _ => 2) - D - D * D - Bᵀ * B := by
  dsimp only
  let A := G.adjMatrix R
  have sym (u v : V) : A v u = A u v :=
    congrFun (congrFun (show Aᵀ = A from G.transpose_adjMatrix) u) v
  ext s t
  have h := congrFun (congrFun (adjacency_equation G R hG) s.val.val) t.val.val
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, of_apply, mul_one] at h
  rw [sum_vertices G z, root_zero G z R t.val, mul_zero, zero_add, sum_fan_parts G hG z I hI,
    sum_exterior_parts G hG z I hI] at h
  have hZero : (∑ b : Omitted I, A s.val.val (omittedLeaf G hG z I b).val *
      A (omittedLeaf G hG z I b).val t.val.val) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    exact mul_eq_zero_of_right _ (omitted_common_zero G hG z I R b t)
  rw [hZero, add_zero] at h
  have hFan : (∑ a : Active I, A s.val.val (activeLeaf G hG z I a).val *
      A (activeLeaf G hG z I a).val t.val.val) =
      ((incidence G hG z I R)ᵀ * incidence G hG z I R) s t := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (· * _) (sym _ _)
  have hX : ((contacts G hG z I R)ᵀ * contacts G hG z I R) s t =
      (∑ a : Active I, ∑ b : Omitted I,
        A s.val.val (mixed G hG z I a b).val * A (mixed G hG z I a b).val t.val.val) +
      ∑ q : Opposite G hG z I, A s.val.val q.val.val * A q.val.val t.val.val := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ a : Active I, ∑ b : Omitted I, A (mixed G hG z I a b).val s.val.val * _) +
      (∑ q : Opposite G hG z I, A q.val.val s.val.val * _) = _
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg (· * _) (sym _ _)
    · apply Finset.sum_congr rfl
      intro q _
      exact congrArg (· * _) (sym _ _)
  have hId : (1 : Matrix V V R) s.val.val t.val.val =
      (1 : Matrix (Common G hG z I) (Common G hG z I) R) s t := by simp [Matrix.one_apply]
  rw [hFan, ← hX, hId] at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  change ((incidence G hG z I R)ᵀ * incidence G hG z I R) s t +
    ((internal G hG z I R * internal G hG z I R) s t +
      ((contacts G hG z I R)ᵀ * contacts G hG z I R) s t) + internal G hG z I R s t = _ at h
  linear_combination h

/-- Quadratic form after subtracting the means of the nine contact classes. -/
def contactEnergy (w : Common G hG z I → ℚ) : ℚ :=
  let D := internal G hG z I ℚ
  let B := incidence G hG z I ℚ
  let C := (12 : ℚ) • 1 + of (fun _ _ => 2) - D - D * D - Bᵀ * B
  let m := mixedMargin G hG z I ℚ
  let q := fun s => ∑ t, D t s
  12 * (w ⬝ᵥ (C *ᵥ w)) - 2 * ∑ a, (m a ⬝ᵥ w)^2 - (q ⬝ᵥ w)^2

private theorem variance_identity {J : Type*} [Fintype J] (x : J → ℚ) (n m : ℚ)
    (hn : (Fintype.card J : ℚ) = n) (hm : (∑ j, x j) = m) :
    (∑ j, (n * x j - m)^2) = n^2 * ∑ j, x j^2 - n * m^2 := by
  calc
    _ = ∑ j, (n^2 * (x j)^2 - (2*n*m) * x j + m^2) := Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, hn, hm]
      ring

theorem sum_row_actions {F J S : Type*} [CommRing F] [Fintype J] [Fintype S] (B : Matrix J S F)
    (w : S → F) : (∑ j, (B *ᵥ w) j) = (fun s => ∑ j, B j s) ⬝ᵥ w := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

private theorem energy_squares (hI : I.card = 3) (w : Common G hG z I → ℚ) :
    let x := contacts G hG z I ℚ *ᵥ w
    let m := fun a => mixedMargin G hG z I ℚ a ⬝ᵥ w
    let q := (fun s => ∑ t, internal G hG z I ℚ t s) ⬝ᵥ w
    12 * contactEnergy G hG z I w =
      4 * (∑ a : Active I, ∑ b : Omitted I, (6 * x (.inl (a,b)) - m a)^2) +
        ∑ u : Opposite G hG z I, (12 * x (.inr u) - q)^2 := by
  let X := contacts G hG z I ℚ
  let x := X *ᵥ w
  let m := fun a => mixedMargin G hG z I ℚ a ⬝ᵥ w
  let q := (fun s => ∑ t, internal G hG z I ℚ t s) ⬝ᵥ w
  have hm (a : Active I) : (∑ b : Omitted I, x (.inl (a,b))) = m a := by
    have h := sum_row_actions (X.submatrix (fun b => .inl (a,b)) id) w
    change (∑ b : Omitted I, x (.inl (a,b))) = (fun s => ∑ b, contacts G hG z I ℚ (.inl (a,b)) s) ⬝ᵥ w at h
    simpa only [mixed_contact_sum G hG z I ℚ hI] using h
  have hq : (∑ u : Opposite G hG z I, x (.inr u)) = q := by
    have h := sum_row_actions (X.submatrix Sum.inr id) w
    change (∑ u : Opposite G hG z I, x (.inr u)) =
      (fun s => ∑ u, contacts G hG z I ℚ (.inr u) s) ⬝ᵥ w at h
    simpa only [opposite_contact_sum G hG z I ℚ hI] using h
  obtain ⟨_,_,hSix,hTwelve⟩ := region_sizes G hG z I hI
  have hm2 (a : Active I) := variance_identity (fun b => x (.inl (a,b))) 6 (m a) (by exact_mod_cast hSix) (hm a)
  have hq2 := variance_identity (fun u => x (.inr u)) 12 q (by exact_mod_cast hTwelve) hq
  have hn : w ⬝ᵥ ((Xᵀ * X) *ᵥ w) = (∑ a : Active I, ∑ b : Omitted I, (x (.inl (a,b)))^2) +
      ∑ u : Opposite G hG z I, (x (.inr u))^2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    change (∑ v, x v * x v) = _
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, sq]
  dsimp only
  dsimp only [contactEnergy]
  rw [← contact_gram G hG z I ℚ hI]
  change 12 * (12 * (w ⬝ᵥ ((Xᵀ * X) *ᵥ w)) - 2 * ∑ a, (m a)^2 - q^2) =
    4 * (∑ a : Active I, ∑ b : Omitted I, (6 * x (.inl (a,b)) - m a)^2) +
      ∑ u : Opposite G hG z I, (12 * x (.inr u) - q)^2
  simp_rw [hm2, hq2, hn, sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Nonnegativity and the exact equality case. Zero energy reads every individual contact action. -/
theorem contactEnergy_nonneg_and_zero_iff (hI : I.card = 3) (w : Common G hG z I → ℚ) :
    let x := contacts G hG z I ℚ *ᵥ w
    let m := fun a => mixedMargin G hG z I ℚ a ⬝ᵥ w
    let q := (fun s => ∑ t, internal G hG z I ℚ t s) ⬝ᵥ w
    0 ≤ contactEnergy G hG z I w ∧ (contactEnergy G hG z I w = 0 ↔
      (∀ a b, 6 * x (.inl (a,b)) = m a) ∧ (∀ u, 12 * x (.inr u) = q)) := by
  intro x m q
  let f (a : Active I) (b : Omitted I) := (6 * x (.inl (a,b)) - m a)^2
  let g (u : Opposite G hG z I) := (12 * x (.inr u) - q)^2
  have hf (a : Active I) : 0 ≤ ∑ b, f a b := sum_nonneg (fun _ _ => sq_nonneg _)
  have hF : 0 ≤ ∑ a, ∑ b, f a b := sum_nonneg (fun a _ => hf a)
  have hG' : 0 ≤ ∑ u, g u := sum_nonneg (fun _ _ => sq_nonneg _)
  have he := energy_squares G hG z I hI w
  change 12 * contactEnergy G hG z I w = 4 * (∑ a, ∑ b, f a b) + ∑ u, g u at he
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz
    have h1 : (∑ a, ∑ b, f a b) = 0 := by linarith
    have h2 : (∑ u, g u) = 0 := by linarith
    have hz' := (sum_eq_zero_iff_of_nonneg (fun a _ => hf a)).mp h1
    refine ⟨fun a b => ?_, fun u => ?_⟩
    · have h := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (6*x (.inl (a,b)) - m a))).mp
        (hz' a (mem_univ a)) b (mem_univ b)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    · have h := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (12*x (.inr u) - q))).mp h2 u (mem_univ u)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · rintro ⟨hu,hv⟩
    have hf0 (a b) : f a b = 0 := by simp only [f, show 6*x (.inl (a,b)) = m a from hu a b, sub_self, zero_pow (by decide : 2 ≠ 0)]
    have hg0 (u) : g u = 0 := by simp only [g, show 12*x (.inr u) = q from hv u, sub_self, zero_pow (by decide : 2 ≠ 0)]
    simp only [hf0, hg0, sum_const_zero, mul_zero, add_zero] at he
    linarith

end
end FloodAsymmetryContactSums

private theorem matrix_rank_eq_of_ker_eq {F R S C : Type*} [Field F]
    [Fintype R] [Fintype S] [Fintype C] (A : Matrix R C F) (B : Matrix S C F)
    (h : A.mulVecLin.ker = B.mulVecLin.ker) : A.rank = B.rank := by
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [h, ← Matrix.rank] at hA
  rw [← Matrix.rank] at hB
  omega

section

/-!
# Support of an opposite response

A mod-seven eigenvector supported on the opposite cut has two of six
fan labels per supported vertex. The common-neighbor equation restricts
the internal degrees of any small support.
-/

namespace FloodAsymmetryOppositeSupport

open Matrix Finset Module FloodGraphFoundation
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryBalancedWindows FloodAsymmetryOppositeGram
open FloodAsymmetrySharedWindowResponses
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private def support (y : V → K) : Finset V := univ.filter fun v => y v ≠ 0

omit [DecidableEq V] in
@[simp] private theorem mem_support (y : V → K) (v : V) :
    v ∈ support y ↔ y v ≠ 0 := by simp [support]

omit [DecidableEq V] in
private theorem support_nonempty (y : V → K) (hy : y ≠ 0) : (support y).Nonempty := by
  by_contra! h
  apply hy
  funext v
  have hv : v ∉ support y := by rw [h]; exact Finset.notMem_empty v
  simpa using hv

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def neighborsOn (U : Finset V) (v : V) : Finset V := G.neighborFinset v ∩ U

private abbrev degreeOn (U : Finset V) (v : V) : ℕ := (neighborsOn G U v).card

@[simp] private theorem mem_neighborsOn (U : Finset V) (u v : V) :
    v ∈ neighborsOn G U u ↔ G.Adj u v ∧ v ∈ U := by simp [neighborsOn]

private theorem neighborsOn_eq_filter (U : Finset V) (u : V) :
    neighborsOn G U u = U.filter (G.Adj u) := by
  ext v
  simp [and_comm]

private theorem eigen_sum_on_support (y : V → K) (hy : adjacencyShift G *ᵥ y = 0) (u : V) :
    (3 : K) * y u = ∑ v ∈ neighborsOn G (support y) u, y v := by
  have h := congrFun hy u
  simp only [adjacencyShift, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, SimpleGraph.adjMatrix_mulVec_apply, sub_eq_zero] at h
  rw [← Finset.sum_subset (s₁ := neighborsOn G (support y) u) (s₂ := G.neighborFinset u)
    (f := y) (Finset.inter_subset_left) (fun v hv hvOut => by
      have hv' : v ∉ support y := fun hm => hvOut (mem_inter.mpr ⟨hv, hm⟩)
      simpa using hv')] at h
  exact h

private theorem degreeOn_pos_on_support (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    {u : V} (hu : u ∈ support y) : 0 < degreeOn G (support y) u := by
  by_contra! h
  have hEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have he := eigen_sum_on_support G y hy u
  rw [hEmpty, Finset.sum_empty] at he
  exact (mem_support y u).mp hu ((mul_eq_zero.mp he).resolve_left (by decide))

private theorem degreeOn_ge_two_outside_support (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    {u v : V} (hu : u ∈ support y) (hv : v ∉ support y) (hadj : G.Adj u v) :
    2 ≤ degreeOn G (support y) v := by
  have hMem : u ∈ neighborsOn G (support y) v := (mem_neighborsOn G _ _ _).mpr ⟨hadj.symm, hu⟩
  by_contra! h
  change degreeOn G (support y) v < 2 at h
  have hPos : 0 < degreeOn G (support y) v := Finset.card_pos.mpr ⟨u, hMem⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.succ_le_of_lt hPos))
  have hau : u = a := by simpa [ha] using hMem
  have hZero : y v = 0 := by simpa using hv
  have he := eigen_sum_on_support G y hy v
  rw [hZero, mul_zero, ha, Finset.sum_singleton, ← hau] at he
  exact (mem_support y u).mp hu he.symm

private theorem adjMatrix_indicator_mulVec (U : Finset V) :
    G.adjMatrix ℤ *ᵥ (fun v => if v ∈ U then 1 else 0) = fun v => (degreeOn G U v : ℤ) := by
  funext u
  rw [G.adjMatrix_mulVec_apply, Finset.sum_boole]
  congr 1

private theorem sum_neighbor_degrees (hG : G.IsSRGWith 99 14 1 2)
    (U : Finset V) {u : V} (hu : u ∈ U) :
    (∑ w ∈ G.neighborFinset u, (degreeOn G U w : ℤ)) + (degreeOn G U u : ℤ) =
      12 + 2 * (U.card : ℤ) := by
  let x : V → ℤ := fun v => if v ∈ U then 1 else 0
  let J : Matrix V V ℤ := Matrix.of fun _ _ => 1
  have hDeg : G.adjMatrix ℤ *ᵥ x = fun v => (degreeOn G U v : ℤ) :=
    adjMatrix_indicator_mulVec G U
  have hJ : (J *ᵥ x) u = (U.card : ℤ) := by
    simp only [mulVec, dotProduct, J, of_apply, one_mul, x, Finset.sum_boole]
    simp
  have hEq := congrFun (congrArg (fun M : Matrix V V ℤ => M *ᵥ x)
    (adjacency_equation G ℤ hG)) u
  change ((G.adjMatrix ℤ * G.adjMatrix ℤ + G.adjMatrix ℤ) *ᵥ x) u =
    (((12 : ℤ) • 1 + (2 : ℤ) • J) *ᵥ x) u at hEq
  simp only [add_mulVec, Pi.add_apply, ← mulVec_mulVec, hDeg, G.adjMatrix_mulVec_apply,
    smul_mulVec, Pi.smul_apply, one_mulVec, smul_eq_mul, hJ, x, hu, if_true, mul_one] at hEq
  exact hEq

/-- The unused common-neighbor incidences at a vertex of the support. -/
private theorem support_neighbor_defect (hG : G.IsSRGWith 99 14 1 2)
    (U : Finset V) {u : V} (hu : u ∈ U) :
    (∑ w ∈ neighborsOn G U u, ((degreeOn G U w : ℤ) - 1)) +
      (∑ w ∈ G.neighborFinset u \ U, ((degreeOn G U w : ℤ) - 2)) =
      2 * ((U.card : ℤ) - 8) := by
  let A := neighborsOn G U u
  let B := G.neighborFinset u \ U
  have hDis : Disjoint A B := Finset.disjoint_left.mpr fun v hv hw =>
    (Finset.mem_sdiff.mp hw).2 ((mem_neighborsOn G _ _ _).mp hv).2
  have hUnion : A ∪ B = G.neighborFinset u := by
    ext v
    simp only [A, B, mem_union, mem_neighborsOn, mem_sdiff, SimpleGraph.mem_neighborFinset]
    tauto
  have hSum := Finset.sum_union (f := fun w => (degreeOn G U w : ℤ)) hDis
  have hSize := Finset.card_union_of_disjoint hDis
  rw [hUnion, SimpleGraph.card_neighborFinset_eq_degree, hG.regular u] at hSize
  rw [hUnion] at hSum
  have he := sum_neighbor_degrees G hG U hu
  change (∑ w ∈ A, ((degreeOn G U w : ℤ) - 1)) + (∑ w ∈ B, ((degreeOn G U w : ℤ) - 2)) = _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  change _ + (A.card : ℤ) = _ at he
  omega

private theorem sum_over_neighborsOn (U L : Finset V) (f : V → ℤ) :
    (∑ u ∈ U, ∑ v ∈ neighborsOn G L u, f v) =
      ∑ v ∈ L, (degreeOn G U v : ℤ) * f v := by
  simp_rw [neighborsOn_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [G.adj_comm _ v]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, degreeOn, neighborsOn_eq_filter]

/-- For a nonzero eigenvector with two of six external labels at every
supported vertex, the support is at least eight and the total internal
degree defect is at most twice the product of its size minus four and
its size minus nine. -/
theorem labeled_eigenvector_support_defect (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy0 : y ≠ 0) (hy : adjacencyShift G *ᵥ y = 0)
    (L : Finset V) (hL : L.card = 6) (hDis : Disjoint (support y) L)
    (hLabels : ∀ u ∈ support y, degreeOn G L u = 2) :
    let U := support y
    let s := (U.card : ℤ)
    8 ≤ U.card ∧
      (∑ w ∈ U, (degreeOn G U w : ℤ) * ((degreeOn G U w : ℤ) - 1)) ≤ 2 * (s - 4) * (s - 9) := by
  dsimp only
  let U := support y
  let d (v : V) := (degreeOn G U v : ℤ)
  let s := (U.card : ℤ)
  have hNonneg (u : V) (hu : u ∈ U) (w : V) (hw : w ∈ G.neighborFinset u \ U) : 0 ≤ d w - 2 := by
    have h := degreeOn_ge_two_outside_support G y hy hu (Finset.mem_sdiff.mp hw).2
      ((SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1)
    change 0 ≤ (degreeOn G U w : ℤ) - 2
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hInside (u : V) : 0 ≤ ∑ w ∈ neighborsOn G U u, (d w - 1) := by
    apply Finset.sum_nonneg
    intro w hw
    have h := degreeOn_pos_on_support G y hy ((mem_neighborsOn G _ _ _).mp hw).2
    change 0 ≤ (degreeOn G U w : ℤ) - 1
    exact sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt h)
  obtain ⟨v, hv⟩ := support_nonempty y hy0
  have hEight : 8 ≤ U.card := by
    have hDef := support_neighbor_defect G hG U hv
    have hOut := Finset.sum_nonneg (fun w hw => hNonneg v hv w hw)
    change (∑ w ∈ neighborsOn G U v, (d w - 1)) + (∑ w ∈ G.neighborFinset v \ U, (d w - 2)) =
      2 * ((U.card : ℤ) - 8) at hDef
    have h := add_nonneg (hInside v) hOut
    rw [hDef] at h
    have hs : (8 : ℤ) ≤ (U.card : ℤ) := by linarith
    exact_mod_cast hs
  refine ⟨hEight, ?_⟩
  have hRow (u : V) (hu : u ∈ U) :
      (∑ w ∈ neighborsOn G U u, (d w - 1)) + (∑ a ∈ neighborsOn G L u, (d a - 2)) ≤ 2 * (s - 8) := by
    have hSub : neighborsOn G L u ⊆ G.neighborFinset u \ U := by
      intro a ha
      obtain ⟨hAdj, hIn⟩ := (mem_neighborsOn G _ _ _).mp ha
      exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u a).mpr hAdj,
        fun hm => Finset.disjoint_left.mp hDis hm hIn⟩
    have hPartial := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => d a - 2) hSub
      (fun a ha _ => hNonneg u hu a ha)
    have hTotal := support_neighbor_defect G hG U hu
    change (∑ w ∈ neighborsOn G U u, (d w - 1)) + (∑ w ∈ G.neighborFinset u \ U, (d w - 2)) =
      2 * (s - 8) at hTotal
    rw [← hTotal]
    exact add_le_add_right hPartial _
  have hTotal := Finset.sum_le_sum hRow
  rw [Finset.sum_add_distrib, sum_over_neighborsOn G U U (fun w => d w - 1),
    sum_over_neighborsOn G U L (fun w => d w - 2),
    Finset.sum_const, nsmul_eq_mul] at hTotal
  have hLabelDegree : (∑ a ∈ L, d a) = 2 * s := by
    have h := sum_over_neighborsOn G U L (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    change (∑ u ∈ U, (degreeOn G L u : ℤ)) = ∑ a ∈ L, d a at h
    have h' : (∑ u ∈ U, (degreeOn G L u : ℤ)) = ∑ _u ∈ U, (2 : ℤ) :=
      Finset.sum_congr rfl (fun u hu => by simp [hLabels u hu])
    rw [h', Finset.sum_const, nsmul_eq_mul] at h
    exact h.symm.trans (mul_comm _ _)
  have hLabelBudget : 10 * s - 72 ≤ ∑ a ∈ L, d a * (d a - 2) := by
    calc
      _ = ∑ a ∈ L, (5 * d a - 12) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hLabelDegree, Finset.sum_const, nsmul_eq_mul, hL]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        have h : 0 ≤ (d a - 3) * (d a - 4) := by
          by_cases ha : d a ≤ 3
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          · exact mul_nonneg (by omega) (by omega)
        nlinarith
  change (∑ w ∈ U, d w * (d w - 1)) ≤ 2 * (s - 4) * (s - 9)
  change (∑ w ∈ U, d w * (d w - 1)) + (∑ a ∈ L, d a * (d a - 2)) ≤ s * (2 * (s - 8)) at hTotal
  nlinarith

section Induced

private abbrev EigenSum (x : V → K) : Prop :=
  ∀ u, (3 : K) * x u = ∑ v ∈ G.neighborFinset u, x v

omit [DecidableEq V] in
private theorem degree_positive_of_full_eigen (x : V → K)
    (he : EigenSum G x) (hn : ∀ u, x u ≠ 0) (u : V) : 0 < G.degree u := by
  by_contra! h
  rw [← G.card_neighborFinset_eq_degree] at h
  have hx := he u
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h), Finset.sum_empty] at hx
  exact hn u ((mul_eq_zero.mp hx).resolve_left (by decide))

omit [DecidableEq V] in
private theorem leaf_neighborFinset {u v : V} (h : G.degree u = 1) (ha : G.Adj u v) :
    G.neighborFinset u = {v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [ha]
  · simp [G.card_neighborFinset_eq_degree, h]

private theorem two_neighbors {u v : V} (h : G.degree u = 2) (ha : G.Adj u v) :
    ∃ w, w ≠ v ∧ G.neighborFinset u = {v, w} := by
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr ha
  have hc : ((G.neighborFinset u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree, h]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hm : w ∈ (G.neighborFinset u).erase v := by simp [hw]
  exact ⟨w, (Finset.mem_erase.mp hm).1, by rw [← Finset.insert_erase hv, hw]⟩

omit [DecidableEq V] in
private theorem no_isolated_edge (x : V → K) (he : EigenSum G x) (hn : ∀ u, x u ≠ 0)
    {u v : V} (hu : G.neighborFinset u = {v}) (hv : G.neighborFinset v = {u}) : False := by
  have hU : (3 : K) * x u = x v := by simpa only [hu, Finset.sum_singleton] using he u
  have hV : (3 : K) * x v = x u := by simpa only [hv, Finset.sum_singleton] using he v
  have h : (8 : K) * x u = 0 := by linear_combination 3 * hU + hV
  exact hn u ((mul_eq_zero.mp h).resolve_left (by decide))

private theorem card_ge_three_of_full_eigen (x : V → K) (he : EigenSum G x)
    (hn : ∀ u, x u ≠ 0) [Nonempty V] : 3 ≤ Fintype.card V := by
  classical
  by_contra! h
  have hDeg (u : V) : G.degree u = 1 := by
    have hp := degree_positive_of_full_eigen G x he hn u
    have hSub : G.neighborFinset u ⊆ univ.erase u := by
      intro v hv
      have ha := (G.mem_neighborFinset u v).mp hv
      simp [ha.ne.symm]
    have hLe := Finset.card_le_card hSub
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u), card_univ] at hLe
    omega
  let u : V := Classical.choice inferInstance
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hDeg u])
  have hUV : G.Adj u v := (G.mem_neighborFinset u v).mp (by simp [hv])
  exact no_isolated_edge G x he hn hv (leaf_neighborFinset G (hDeg v) hUV.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem card_le_of_closed_connected (hc : G.Connected) (S : Finset V)
    (hS : S.Nonempty) (hClosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    Fintype.card V ≤ S.card := by
  obtain ⟨u, hu⟩ := hS
  have hWalk {a b : V} (p : G.Walk a b) : a ∈ S → b ∈ S := by
    induction p with
    | nil => exact id
    | cons hab p ih => exact fun ha => ih (hClosed _ ha _ hab)
  have hSub : univ ⊆ S := fun v _ =>
    ((hc.preconnected u v).elim fun p => hWalk p hu)
  simpa only [card_univ] using Finset.card_le_card hSub

/-- In a full-support eigenvector at three, a leaf in a connected
graph of maximum degree two forces the component to be a three-path. -/
private theorem card_le_three_of_leaf (x : V → K) (he : EigenSum G x)
    (hn : ∀ u, x u ≠ 0) (hc : G.Connected)
    (hMax : ∀ u, G.degree u ≤ 2) {u : V} (hu : G.degree u = 1) :
    Fintype.card V ≤ 3 := by
  classical
  obtain ⟨v, hNv⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hu])
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (by simp [hNv])
  have hv : G.degree v = 2 := by
    have hPos := degree_positive_of_full_eigen G x he hn v
    have hLe := hMax v
    by_contra! h
    have hOne : G.degree v = 1 := by omega
    exact no_isolated_edge G x he hn hNv (leaf_neighborFinset G hOne huv.symm)
  obtain ⟨w, hwu, hNbr⟩ := two_neighbors G hv huv.symm
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (by simp [hNbr])
  have hU : (3 : K) * x u = x v := by simpa only [hNv, Finset.sum_singleton] using he u
  have hV : (3 : K) * x v = x u + x w := by
    simpa only [hNbr, Finset.sum_pair hwu.symm] using he v
  have hWU : x w = x u := by
    have h : (8 : K) * x u = x w := by linear_combination 3 * hU + hV
    simpa only [show (8 : K) = 1 by decide, one_mul] using h.symm
  have hw : G.degree w = 1 := by
    have hPos := degree_positive_of_full_eigen G x he hn w
    have hLe := hMax w
    by_contra! h
    have hTwo : G.degree w = 2 := by omega
    obtain ⟨t, ht, hNt⟩ := two_neighbors G hTwo hvw.symm
    have hW : (3 : K) * x w = x v + x t := by
      simpa only [hNt, Finset.sum_pair ht.symm] using he w
    exact hn t (by linear_combination hU + 3 * hWU - hW)
  have hNw := leaf_neighborFinset G hw hvw.symm
  let S : Finset V := {u, v, w}
  have hClosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S := by
    intro a ha b hab
    simp only [S, mem_insert, mem_singleton] at ha
    have hm := (G.mem_neighborFinset a b).mpr hab
    rcases ha with rfl | rfl | rfl
    · have h : b = v := by simpa [hNv] using hm
      simp [S, h]
    · simp only [hNbr, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp [S]
    · have h : b = v := by simpa [hNw] using hm
      simp [S, h]
  have hCard : S.card = 3 := by
    simp [S, huv.ne, hwu.symm, hvw.ne]
  have h := card_le_of_closed_connected G hc S ⟨u, by simp [S]⟩ hClosed
  rwa [hCard] at h

omit [DecidableRel G.Adj] in
private theorem exists_fourth_vertex (hCard : Fintype.card V = 4) {u a b : V}
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) :
    ∃ c, c ≠ u ∧ c ≠ a ∧ c ≠ b ∧ (univ : Finset V) = {u, a, b, c} := by
  have hlt : ({u, a, b} : Finset V).card < (univ : Finset V).card := by
    simp [hua, hub, hab, hCard]
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hc
  refine ⟨c, hc.1, hc.2.1, hc.2.2, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [hCard, hua, hub, Ne.symm hc.1, hab, Ne.symm hc.2.1, Ne.symm hc.2.2]

private theorem neighborFinset_eq_pair {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w)
    (hne : u ≠ w) (hd : G.degree v = 2) : G.neighborFinset v = {u, w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hu, hw]
  · simp [G.card_neighborFinset_eq_degree, hd, card_pair hne]

private theorem no_regular_two_card_four (hCard : Fintype.card V = 4)
    (hTwo : ∀ v, G.degree v = 2) (x : V → K) (he : EigenSum G x)
    (hn : ∀ u, x u ≠ 0) [Nonempty V] : False := by
  classical
  let u : V := Classical.choice inferInstance
  obtain ⟨a, b, hab, hNu⟩ := Finset.card_eq_two.mp (by rw [G.card_neighborFinset_eq_degree, hTwo u])
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (by simp [hNu])
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (by simp [hNu])
  obtain ⟨c, hcu, hca, hcb, hAll⟩ := exists_fourth_vertex hCard hua.ne hub.ne hab
  have huc : ¬ G.Adj u c := by
    intro hac
    have hm := (G.mem_neighborFinset u c).mpr hac
    simp [hNu, hca, hcb] at hm
  have hNc : G.neighborFinset c = {a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hm : w ∈ (univ : Finset V) := mem_univ _
      rw [hAll] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact (huc ((G.mem_neighborFinset c u).mp hw).symm).elim
      · simp
      · simp
      · simp at hw
    · simp [card_pair hab, G.card_neighborFinset_eq_degree, hTwo c]
  have hcaAdj : G.Adj c a := (G.mem_neighborFinset c a).mp (by simp [hNc])
  have hcbAdj : G.Adj c b := (G.mem_neighborFinset c b).mp (by simp [hNc])
  have hNa := neighborFinset_eq_pair G hua.symm hcaAdj.symm hcu.symm (hTwo a)
  have hNb := neighborFinset_eq_pair G hub.symm hcbAdj.symm hcu.symm (hTwo b)
  have hU : (3 : K) * x u = x a + x b := by simpa only [hNu, Finset.sum_pair hab] using he u
  have hC : (3 : K) * x c = x a + x b := by simpa only [hNc, Finset.sum_pair hab] using he c
  have hA : (3 : K) * x a = x u + x c := by simpa only [hNa, Finset.sum_pair hcu.symm] using he a
  have hB : (3 : K) * x b = x u + x c := by simpa only [hNb, Finset.sum_pair hcu.symm] using he b
  have hxCU : x c = x u := mul_left_cancel₀ (show (3 : K) ≠ 0 by decide) (hC.trans hU.symm)
  have hxBA : x b = x a := mul_left_cancel₀ (show (3 : K) ≠ 0 by decide) (hB.trans hA.symm)
  have h : (5 : K) * x u = 0 := by rw [hxCU] at hA; rw [hxBA] at hU; linear_combination 3 * hU + 2 * hA
  exact hn u ((mul_eq_zero.mp h).resolve_left (by decide))

private theorem no_full_eigen_card_four (hCard : Fintype.card V = 4) (hc : G.Connected)
    (hUnique : ∀ {u v a b}, G.Adj u v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b)
    (x : V → K) (he : EigenSum G x) (hn : ∀ u, x u ≠ 0) : False := by
  classical
  letI : Nonempty V := hc.nonempty
  by_cases hMax : ∀ u, G.degree u ≤ 2
  · by_cases hLeaf : ∃ u, G.degree u = 1
    · obtain ⟨u, hu⟩ := hLeaf
      have h := card_le_three_of_leaf G x he hn hc hMax hu
      omega
    · have hTwo (u : V) : G.degree u = 2 := by
        have hPos := degree_positive_of_full_eigen G x he hn u
        have hNot : G.degree u ≠ 1 := fun h => hLeaf ⟨u, h⟩
        have hLe := hMax u
        omega
      exact no_regular_two_card_four G hCard hTwo x he hn
  push Not at hMax
  obtain ⟨u, hu⟩ := hMax
  have hNsub (v : V) : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    have h := (G.mem_neighborFinset v w).mp hw
    simp [h.ne.symm]
  have hSize : (univ.erase u).card = 3 := by rw [card_erase_of_mem (mem_univ u), card_univ, hCard]
  have hNu : G.neighborFinset u = univ.erase u := by
    refine Finset.eq_of_subset_of_card_le (hNsub u) ?_
    rw [G.card_neighborFinset_eq_degree, hSize]
    omega
  have hU_adj (v : V) (hv : v ≠ u) : G.Adj u v :=
    (G.mem_neighborFinset u v).mp (by simp [hNu, hv])
  by_cases hEdge : ∃ a b, a ≠ u ∧ b ≠ u ∧ G.Adj a b
  · obtain ⟨a, b, hau, hbu, hab⟩ := hEdge
    obtain ⟨c, hcu, hca, hcb, hAll⟩ := exists_fourth_vertex hCard hau.symm hbu.symm hab.ne
    have hua := hU_adj a hau
    have hub := hU_adj b hbu
    have huc := hU_adj c hcu
    have hac : ¬ G.Adj a c := fun h => hcb (hUnique hua huc h hub hab)
    have hbc : ¬ G.Adj b c := fun h => hca (hUnique hub huc h hua hab.symm)
    have hNu' : G.neighborFinset u = {a, b, c} := by
      rw [hNu, hAll]
      simp [hau.symm, hbu.symm, hcu.symm]
    have hNa : G.neighborFinset a = {u, b} := by
      ext v
      have hv : v ∈ (univ : Finset V) := mem_univ _
      rw [hAll] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hua.symm, hab, hac, hau, hab.ne, hcu, hcb]
    have hNb : G.neighborFinset b = {u, a} := by
      ext v
      have hv : v ∈ (univ : Finset V) := mem_univ _
      rw [hAll] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hub.symm, hab.symm, hbc, hbu, hab.ne.symm, hcu, hca]
    have hNc : G.neighborFinset c = {u} := by
      have hca' : ¬ G.Adj c a := fun h => hac h.symm
      have hcb' : ¬ G.Adj c b := fun h => hbc h.symm
      ext v
      have hv : v ∈ (univ : Finset V) := mem_univ _
      rw [hAll] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [huc.symm, hca', hcb', hau, hbu, hcu]
    have hU : (3 : K) * x u = x a + (x b + x c) := by
      have h := he u
      rwa [hNu', Finset.sum_insert (by simp [hab.ne, hca.symm]), Finset.sum_pair hcb.symm] at h
    have hA : (3 : K) * x a = x u + x b := by simpa only [hNa, Finset.sum_pair hbu.symm] using he a
    have hB : (3 : K) * x b = x u + x a := by simpa only [hNb, Finset.sum_pair hau.symm] using he b
    have hC : (3 : K) * x c = x u := by simpa only [hNc, Finset.sum_singleton] using he c
    have habX : x a = x b := by
      have h : (4 : K) * x a = 4 * x b := by linear_combination hA - hB
      exact mul_left_cancel₀ (by decide) h
    have hSum : x a + x b = x u := by linear_combination hA - 2 * habX
    have h : (5 : K) * x u = 0 := by linear_combination 3 * hU + 3 * hSum + hC
    exact hn u ((mul_eq_zero.mp h).resolve_left (by decide))
  · have hLeaf (v : V) (hv : v ∈ G.neighborFinset u) : G.neighborFinset v = {u} := by
      have huv := (G.mem_neighborFinset u v).mp hv
      ext w
      by_cases hw : w = u
      · subst w
        simp [huv.symm]
      · have hNot : ¬ G.Adj v w := fun h => hEdge ⟨v, w, huv.ne.symm, hw, h⟩
        simp [hw, hNot]
    have hSum : (∑ v ∈ G.neighborFinset u, (3 : K) * x v) = (3 : K) * x u := by
      calc
        _ = ∑ _v ∈ G.neighborFinset u, x u := Finset.sum_congr rfl (fun v hv =>
          by simpa only [hLeaf v hv, Finset.sum_singleton] using he v)
        _ = _ := by rw [Finset.sum_const, hNu, hSize, nsmul_eq_mul]; rfl
    rw [← Finset.mul_sum] at hSum
    have h : (6 : K) * x u = 0 := by linear_combination 3 * he u + hSum
    exact hn u ((mul_eq_zero.mp h).resolve_left (by decide))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def componentVertexEquiv : (Σ C : G.ConnectedComponent, ↥C.supp) ≃ V where
  toFun v := v.2.val
  invFun v := ⟨G.connectedComponentMk v, ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨C, v, hv⟩
    have h := (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv
    subst C
    rfl
  right_inv := by intro; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem component_neighbor_subset (C : G.ConnectedComponent) (v : C.supp) :
    G.neighborSet v.val ⊆ C.supp :=
  fun _ h => C.mem_supp_of_adj_mem_supp v.property h

private theorem component_eigen_sum (C : G.ConnectedComponent) (x : V → K)
    (he : EigenSum G x) : EigenSum (G.induce C.supp) (fun v => x v.val) := by
  intro v
  have h := he v.val
  rw [← G.map_neighborFinset_induce_of_neighborSet_subset (component_neighbor_subset G C v),
    Finset.sum_map] at h
  exact h

set_option maxHeartbeats 1200000 in
/-- Ten vertices with at most twelve internal degree defects cannot
carry an everywhere nonzero eigenvector at three. -/
private theorem no_full_eigen_card_ten_of_defect (hCard : Fintype.card V = 10)
    (hUnique : ∀ {u v a b}, G.Adj u v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b)
    (x : V → K) (he : EigenSum G x) (hn : ∀ u, x u ≠ 0)
    (hDefect : (∑ v, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1)) ≤ 12) : False := by
  classical
  let n (C : G.ConnectedComponent) := Fintype.card C.supp
  let m (C : G.ConnectedComponent) := Nat.card (G.induce C.supp).edgeSet
  let c := Fintype.card G.ConnectedComponent
  have hVert : (∑ C, n C) = 10 := by
    have h := Fintype.card_congr (componentVertexEquiv G)
    rwa [Fintype.card_sigma, hCard] at h
  have hCpos (C : G.ConnectedComponent) : 3 ≤ n C := by
    letI : Nonempty C.supp := C.connected_toSimpleGraph.nonempty
    exact card_ge_three_of_full_eigen (G.induce C.supp) _ (component_eigen_sum G C x he)
      (fun v => hn v.val)
  have hCne (C : G.ConnectedComponent) : n C ≠ 4 := by
    intro h
    exact no_full_eigen_card_four (G.induce C.supp) h C.connected_toSimpleGraph
      (fun hu ha hb hc hd => Subtype.ext (hUnique hu ha hb hc hd))
      _ (component_eigen_sum G C x he) (fun v => hn v.val)
  have hThreeC : 3 * c ≤ 10 := by
    have h := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent)) (fun C _ => hCpos C)
    rw [hVert, Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
    exact h
  have hTwoC : c ≤ 2 := by
    by_contra! hc
    have hc3 : c = 3 := by omega
    by_cases hBig : ∃ C, 5 ≤ n C
    · obtain ⟨C, hC⟩ := hBig
      have hRest := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent).erase C)
        (fun D _ => hCpos D)
      rw [Finset.sum_const, card_erase_of_mem (mem_univ C), card_univ,
        show Fintype.card G.ConnectedComponent = 3 from hc3] at hRest
      norm_num [nsmul_eq_mul] at hRest
      have hSum := Finset.sum_erase_add univ n (mem_univ C)
      rw [hVert] at hSum
      omega
    · have hAll (C : G.ConnectedComponent) : n C = 3 := by
        have hLo := hCpos C
        have hNe := hCne C
        have hHi : ¬ 5 ≤ n C := fun h => hBig ⟨C, h⟩
        omega
      simp_rw [hAll, Finset.sum_const, card_univ, show Fintype.card G.ConnectedComponent = 3 from hc3] at hVert
      norm_num [nsmul_eq_mul] at hVert
  have hCM (C : G.ConnectedComponent) : n C ≤ m C + 1 := by
    have h := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    change Nat.card C.supp ≤ m C + 1 at h
    rwa [Nat.card_eq_fintype_card] at h
  have hSumM : 8 ≤ ∑ C, m C := by
    have h := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent)) (fun C _ => hCM C)
    rw [hVert, Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    change 10 ≤ (∑ C, m C) + c at h
    omega
  have hDegreeSum : (∑ v, G.degree v) = 2 * ∑ C, m C := by
    rw [← Equiv.sum_comp (componentVertexEquiv G) (fun v => G.degree v), Fintype.sum_sigma,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    change (∑ v : C.supp, G.degree v.val) = 2 * m C
    simp_rw [← G.degree_induce_of_neighborSet_subset (component_neighbor_subset G C _)]
    rw [(G.induce C.supp).sum_degrees_eq_twice_card_edges]
    change 2 * (G.induce C.supp).edgeFinset.card = 2 * Nat.card (G.induce C.supp).edgeSet
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hDegPos (v : V) : (1 : ℤ) ≤ G.degree v := by
    exact_mod_cast Nat.succ_le_of_lt (degree_positive_of_full_eigen G x he hn v)
  have hDiff (v : V) : 0 ≤ ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - 2) := by
    have hv := hDegPos v
    by_cases h : (G.degree v : ℤ) = 1
    · rw [h, sub_self, zero_mul]
    · exact mul_nonneg (by omega) (by omega)
  have hLower : 2 * (∑ v, (G.degree v : ℤ)) - 20 ≤
      ∑ v, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) := by
    calc
      _ = ∑ v, (2 * (G.degree v : ℤ) - 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, hCard, nsmul_eq_mul]
        norm_num
      _ ≤ _ := Finset.sum_le_sum (fun v _ => by nlinarith [hDiff v])
  have hCastDegreeSum : (∑ v, (G.degree v : ℤ)) = 2 * ∑ C, (m C : ℤ) := by exact_mod_cast hDegreeSum
  have hCastM : (8 : ℤ) ≤ ∑ C, (m C : ℤ) := by exact_mod_cast hSumM
  have hM : (∑ C, (m C : ℤ)) = 8 := by linarith
  have hDegreeLe : ∀ v, G.degree v ≤ 2 := by
    intro v
    have hOne := Finset.single_le_sum (s := (univ : Finset V)) (fun u _ => hDiff u) (mem_univ v)
    have hTerm (u : V) : ((G.degree u : ℤ) - 1) * ((G.degree u : ℤ) - 2) =
        (G.degree u : ℤ) * ((G.degree u : ℤ) - 1) - 2 * (G.degree u : ℤ) + 2 := by ring
    simp only [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hCastDegreeSum, hM, Finset.sum_const, card_univ, hCard, nsmul_eq_mul] at hOne
    norm_num at hOne
    have hBound : ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - 2) ≤ 0 := by
      rw [hTerm v]
      linarith only [hOne, hDefect]
    by_contra! h
    have hGe : (3 : ℤ) ≤ G.degree v := by exact_mod_cast Nat.succ_le_of_lt h
    exact (not_lt_of_ge hBound) (mul_pos (by omega) (by omega))
  have hTwo : c = 2 := by
    have hs := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent)) (fun C _ => hCM C)
    rw [hVert, Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
    have hm : (∑ C, m C) = 8 := by exact_mod_cast hM
    change 10 ≤ (∑ C, m C) + c at hs
    omega
  have hCE (C : G.ConnectedComponent) : n C = m C + 1 := by
    have hNonneg (D : G.ConnectedComponent) : 0 ≤ (m D : ℤ) + 1 - (n D : ℤ) := by
      have h : (n D : ℤ) ≤ (m D : ℤ) + 1 := by exact_mod_cast hCM D
      omega
    have hp := Finset.single_le_sum (s := (univ : Finset G.ConnectedComponent))
      (fun D _ => hNonneg D) (mem_univ C)
    have hv : (∑ D, (n D : ℤ)) = 10 := by exact_mod_cast hVert
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_univ,
      show Fintype.card G.ConnectedComponent = 2 from hTwo, nsmul_eq_mul, hM, hv] at hp
    have hl := hNonneg C
    omega
  have hLarge : ∃ C, 3 < n C := by
    by_contra! h
    have hl := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent)) (fun C _ => h C)
    rw [hVert, Finset.sum_const, card_univ, show Fintype.card G.ConnectedComponent = 2 from hTwo] at hl
    norm_num [nsmul_eq_mul] at hl
  obtain ⟨C, hBig⟩ := hLarge
  let J := G.induce C.supp
  let y : C.supp → K := fun u => x u.val
  have hy : EigenSum J y := component_eigen_sum G C x he
  have hY : ∀ v, y v ≠ 0 := fun v => hn v.val
  have hMax (v : C.supp) : J.degree v ≤ 2 :=
    (G.degree_induce_of_neighborSet_subset (component_neighbor_subset G C v)).trans_le (hDegreeLe v.val)
  have hLeaf : ∃ v, J.degree v = 1 := by
    by_contra! hnLeaf
    have hMin (v : C.supp) : 2 ≤ J.degree v := by
      have hp := degree_positive_of_full_eigen J y hy hY v
      have h := hnLeaf v
      omega
    have hs := Finset.sum_le_sum (s := (univ : Finset C.supp)) (fun v _ => hMin v)
    have hEdge : J.edgeFinset.card = Nat.card J.edgeSet := by
      rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, J.sum_degrees_eq_twice_card_edges, hEdge] at hs
    have hs' : n C * 2 ≤ 2 * m C := hs
    have hc' := hCE C
    omega
  obtain ⟨v, hv⟩ := hLeaf
  have hSmall := card_le_three_of_leaf J y hy hY C.connected_toSimpleGraph hMax hv
  change 3 < Fintype.card C.supp at hBig
  omega

end Induced

/-- Two of six external labels per supported vertex force an eigenvector
for three modulo seven to have at least eleven nonzero coordinates. -/
theorem labeled_eigenvector_support_ge_eleven (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy0 : y ≠ 0) (hy : adjacencyShift G *ᵥ y = 0)
    (L : Finset V) (hL : L.card = 6) (hDis : Disjoint (support y) L)
    (hLabels : ∀ u ∈ support y, degreeOn G L u = 2) :
    11 ≤ (support y).card := by
  classical
  let U := support y
  let H := G.induce (↑U : Set V)
  let x : ↥U → K := fun u => y u.val
  have hNbr (u : ↥U) :
      (H.neighborFinset u).map (Function.Embedding.subtype (· ∈ U)) = neighborsOn G U u.val := by
    ext w
    rw [Finset.mem_map, mem_neighborsOn]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(H.mem_neighborFinset u v).mp hv, v.property⟩
    · rintro ⟨hAdj, hU⟩
      exact ⟨⟨w, hU⟩, (H.mem_neighborFinset u ⟨w, hU⟩).mpr hAdj, rfl⟩
  have hDeg (u : ↥U) : H.degree u = degreeOn G U u.val := by
    rw [← H.card_neighborFinset_eq_degree]
    have h := congrArg Finset.card (hNbr u)
    rwa [Finset.card_map] at h
  have hx : EigenSum H x := by
    intro u
    have h := eigen_sum_on_support G y hy u.val
    change (3 : K) * y u.val = ∑ v ∈ neighborsOn G U u.val, y v at h
    rw [← hNbr u, Finset.sum_map] at h
    exact h
  have hNonzero (u : ↥U) : x u ≠ 0 := (mem_support y u.val).mp u.property
  obtain ⟨hEight, hDefect⟩ := labeled_eigenvector_support_defect G hG y hy0 hy L hL hDis hLabels
  have hDef : (∑ u : ↥U, (H.degree u : ℤ) * ((H.degree u : ℤ) - 1)) ≤
      2 * ((U.card : ℤ) - 4) * ((U.card : ℤ) - 9) := by
    simp only [hDeg]
    rw [Finset.sum_coe_sort U (fun u => (degreeOn G U u : ℤ) * ((degreeOn G U u : ℤ) - 1))]
    exact hDefect
  by_contra! hSize
  change U.card < 11 at hSize
  by_cases hTen : U.card = 10
  · have hU : Fintype.card (↥U) = 10 := by rwa [Fintype.card_coe]
    exact no_full_eigen_card_ten_of_defect H hU
      (fun hu ha hb hc hd => Subtype.ext (adjacent_common_unique G hG hu ha hb hc hd))
      x hx hNonzero (by simpa [hTen] using hDef)
  · have hEightNine : U.card = 8 ∨ U.card = 9 := by
      change 8 ≤ U.card at hEight
      omega
    have hZero : (∑ u : ↥U, (H.degree u : ℤ) * ((H.degree u : ℤ) - 1)) ≤ 0 := by
      apply hDef.trans
      rcases hEightNine with h | h <;> rw [h] <;> norm_num
    have hPos (u : ↥U) : (1 : ℤ) ≤ H.degree u := by
      exact_mod_cast Nat.succ_le_of_lt (degree_positive_of_full_eigen H x hx hNonzero u)
    have hAll (u : ↥U) : H.degree u = 1 := by
      have hl := Finset.single_le_sum (s := (univ : Finset ↥U))
        (f := fun v => (H.degree v : ℤ) * ((H.degree v : ℤ) - 1))
        (fun v _ => mul_nonneg (by have h := hPos v; omega) (sub_nonneg.mpr (hPos v))) (mem_univ u)
      have hLe := hl.trans hZero
      by_contra! h
      have hP := hPos u
      have hGe : (2 : ℤ) ≤ H.degree u := by
        have hd : 2 ≤ H.degree u := by omega
        exact_mod_cast hd
      exact (not_lt_of_ge hLe) (mul_pos (by omega) (by omega))
    obtain ⟨v, hv⟩ := support_nonempty y hy0
    let u : ↥U := ⟨v, hv⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree, hAll u])
    have huw : H.Adj u w := (H.mem_neighborFinset u w).mp (by simp [hw])
    exact no_isolated_edge H x hx hNonzero hw (leaf_neighborFinset H (hAll w) huw.symm)

private def internalDegreeCost (U : Finset V) (u : V) : ℕ :=
  ∑ w ∈ neighborsOn G U u, (degreeOn G U w - 1)

private abbrev valueCount (y : V → K) (a : K) : ℕ :=
  ((support y).filter fun v => y v = a).card

private theorem oppositeValue_of_two_neighbors (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    {u w : V} (hu : u ∈ support y) (hw : w ∉ support y)
    (haw : G.Adj u w) (hDegree : degreeOn G (support y) w = 2) :
    ∃ v ∈ (support y).filter (fun v => y v = -y u), w ∈ commons G u v := by
  have hMem : u ∈ neighborsOn G (support y) w := (mem_neighborsOn G _ _ _).mpr ⟨haw.symm, hu⟩
  let S := neighborsOn G (support y) w
  have hOne : (S.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hMem]
    change degreeOn G (support y) w - 1 = 1
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hOne
  have hv' : v ∈ S.erase u := by simp [hv]
  obtain ⟨hne, hV⟩ := Finset.mem_erase.mp hv'
  have hEq : insert u {v} = S := by rw [← hv, Finset.insert_erase hMem]
  have hEigen := eigen_sum_on_support G y hy w
  have hZero : y w = 0 := by simpa using hw
  rw [hZero, mul_zero, ← show S = neighborsOn G (support y) w from rfl,
    ← hEq, Finset.sum_pair hne.symm] at hEigen
  obtain ⟨ha, hvSupport⟩ := (mem_neighborsOn G _ _ _).mp hV
  exact ⟨v, Finset.mem_filter.mpr ⟨hvSupport, eq_neg_of_add_eq_zero_right hEigen.symm⟩,
    (mem_commons G).mpr ⟨haw, ha.symm⟩⟩

private theorem oppositeValue_neighbors_card (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy : adjacencyShift G *ᵥ y = 0) {u : V} (hu : u ∈ support y)
    (S : Finset V) (hS : ∀ w ∈ S, w ∉ support y ∧ G.Adj u w ∧ degreeOn G (support y) w = 2) :
    S.card ≤ 2 * valueCount y (-y u) := by
  let T := (support y).filter fun v => y v = -y u
  have hN (w : V) (hw : w ∈ S) : ∃ v ∈ T, w ∈ commons G u v :=
    oppositeValue_of_two_neighbors G y hy hu (hS w hw).1 (hS w hw).2.1 (hS w hw).2.2
  have hSub : S ⊆ T.biUnion (commons G u) := by
    intro w hw
    obtain ⟨v, hv, hCommon⟩ := hN w hw
    exact Finset.mem_biUnion.mpr ⟨v, hv, hCommon⟩
  have hCommons (v : V) (hv : v ∈ T) : (commons G u v).card ≤ 2 := by
    have hne : u ≠ v := by
      intro he
      have h := (Finset.mem_filter.mp hv).2
      rw [← he] at h
      have hz : (2 : K) * y u = 0 := by linear_combination h
      exact (mem_support y u).mp hu ((mul_eq_zero.mp hz).resolve_left (by decide))
    rw [commons_card]
    by_cases ha : G.Adj u v
    · rw [hG.of_adj u v ha]
      decide
    · rw [hG.of_not_adj hne ha]
  calc
    S.card ≤ (T.biUnion (commons G u)).card := Finset.card_le_card hSub
    _ ≤ ∑ v ∈ T, (commons G u v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ T, 2 := Finset.sum_le_sum hCommons
    _ = 2 * valueCount y (-y u) := by simp [T, Nat.mul_comm]

/-- A neighbor outside the support and the two labels spends at least
one unit of degree defect unless it pairs two opposite values. -/
private theorem support_value_budget (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    (L : Finset V) (hDis : Disjoint (support y) L) {u : V} (hu : u ∈ support y)
    (hLabels : degreeOn G L u = 2) (b : ℕ)
    (hLabelCost : 2 * (((support y).card : ℤ) - 8) ≤
      (∑ a ∈ neighborsOn G L u, ((degreeOn G (support y) a : ℤ) - 2)) + (b : ℤ)) :
    internalDegreeCost G (support y) u ≤ b ∧
      12 + internalDegreeCost G (support y) u ≤ degreeOn G (support y) u + b + 2 * valueCount y (-y u) := by
  let U := support y
  let N := G.neighborFinset u
  let F := N \ (U ∪ L)
  let T := F.filter fun v => degreeOn G U v = 2
  let c (v : V) := (degreeOn G U v : ℤ) - 2
  let I := internalDegreeCost G U u
  have hSplit : (N \ U) \ neighborsOn G L u = F := by
    ext v
    simp only [F, N, mem_sdiff, mem_union, mem_neighborsOn, SimpleGraph.mem_neighborFinset]
    tauto
  have hSubset : neighborsOn G L u ⊆ N \ U := by
    intro v hv
    obtain ⟨ha, hl⟩ := (mem_neighborsOn G _ _ _).mp hv
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr ha, fun hm => Finset.disjoint_left.mp hDis hm hl⟩
  have hSum := Finset.sum_sdiff (f := c) hSubset
  rw [hSplit] at hSum
  have hInt : (I : ℤ) = ∑ w ∈ neighborsOn G U u, ((degreeOn G U w : ℤ) - 1) := by
    change ((∑ w ∈ neighborsOn G U u, (degreeOn G U w - 1) : ℕ) : ℤ) = _
    push_cast
    apply Finset.sum_congr rfl
    intro w hw
    have hPos : 1 ≤ degreeOn G U w :=
      Nat.succ_le_of_lt (degreeOn_pos_on_support G y hy ((mem_neighborsOn G _ _ _).mp hw).2)
    rw [Nat.cast_sub hPos]
    norm_num
  have hDef := support_neighbor_defect G hG U hu
  change _ + ∑ w ∈ N \ U, c w = _ at hDef
  rw [← hInt, ← hSum] at hDef
  have hCost : (I : ℤ) + ∑ v ∈ F, c v ≤ b := by
    change 2 * ((U.card : ℤ) - 8) ≤ (∑ a ∈ neighborsOn G L u, c a) + (b : ℤ) at hLabelCost
    linarith
  have hOutside (v : V) (hv : v ∈ F) : v ∉ U ∧ G.Adj u v := by
    simp only [F, N, mem_sdiff, mem_union, SimpleGraph.mem_neighborFinset] at hv
    exact ⟨fun hu => hv.2 (Or.inl hu), hv.1⟩
  have hTwo (v : V) (hv : v ∈ F) : 2 ≤ degreeOn G U v :=
    degreeOn_ge_two_outside_support G y hy hu (hOutside v hv).1 (hOutside v hv).2
  have hNonneg : 0 ≤ ∑ v ∈ F, c v := Finset.sum_nonneg (fun v hv => by
    have h : (2 : ℤ) ≤ degreeOn G U v := by exact_mod_cast hTwo v hv
    simpa [c] using sub_nonneg.mpr h)
  have hCountT : T.card ≤ 2 * valueCount y (-y u) := by
    apply oppositeValue_neighbors_card G hG y hy hu
    intro v hv
    obtain ⟨hvF, h⟩ := Finset.mem_filter.mp hv
    exact ⟨(hOutside v hvF).1, (hOutside v hvF).2, h⟩
  have hExtra : (F.card : ℤ) - (T.card : ℤ) ≤ ∑ v ∈ F, c v := by
    have hSub : T ⊆ F := Finset.filter_subset _ _
    have hSubset' : F \ T ⊆ F := Finset.sdiff_subset
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := c) hSubset'
      (fun v hv _ => by
        have hn : (2 : ℤ) ≤ degreeOn G U v := by exact_mod_cast hTwo v hv
        simpa [c] using sub_nonneg.mpr hn)
    have hSum' : (∑ _v ∈ F \ T, (1 : ℤ)) ≤ ∑ v ∈ F \ T, c v := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hvF, hvT⟩ := Finset.mem_sdiff.mp hv
      have hne : degreeOn G U v ≠ 2 := fun he => hvT (Finset.mem_filter.mpr ⟨hvF, he⟩)
      have hge : 3 ≤ degreeOn G U v := by have h := hTwo v hvF; omega
      have hge' : (3 : ℤ) ≤ degreeOn G U v := by exact_mod_cast hge
      dsimp [c]
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub)] at hSum'
    exact hSum'.trans h
  have hCard : F.card + degreeOn G U u + 2 = 14 := by
    have hTotal := Finset.card_sdiff_add_card_inter N (U ∪ L)
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hDis.mono Finset.inter_subset_right Finset.inter_subset_right)] at hTotal
    change F.card + (degreeOn G U u + degreeOn G L u) = N.card at hTotal
    rw [hLabels, G.card_neighborFinset_eq_degree, hG.regular u] at hTotal
    omega
  have hCountT' : (T.card : ℤ) ≤ 2 * (valueCount y (-y u) : ℤ) := by exact_mod_cast hCountT
  have hCard' : (F.card : ℤ) + (degreeOn G U u : ℤ) + 2 = 14 := by exact_mod_cast hCard
  constructor
  · have h : (I : ℤ) ≤ b := by linarith
    exact_mod_cast h
  · have h : (12 : ℤ) + (I : ℤ) ≤ (degreeOn G U u : ℤ) + (b : ℤ) + 2 * (valueCount y (-y u) : ℤ) := by linarith
    exact_mod_cast h

private theorem internalDegreeCost_lower (U : Finset V) (m : ℕ)
    (hDegree : ∀ v ∈ U, m ≤ degreeOn G U v - 1) (u : V) :
    m * degreeOn G U u ≤ internalDegreeCost G U u := by
  simpa [internalDegreeCost, Nat.mul_comm] using
    (Finset.sum_le_sum (s := neighborsOn G U u)
      (f := fun _ => m) (g := fun v => degreeOn G U v - 1)
      (fun v hv => hDegree v ((mem_neighborsOn G _ _ _).mp hv).2))

private theorem degreeOn_le_of_internal_cost (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    (b : ℕ) (hCost : ∀ u ∈ support y, internalDegreeCost G (support y) u ≤ b) :
    ∀ u ∈ support y, degreeOn G (support y) u ≤ b + 1 := by
  intro u hu
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (degreeOn_pos_on_support G y hy hu)
  obtain ⟨ha, hvS⟩ := (mem_neighborsOn G _ _ _).mp hv
  have huv : u ∈ neighborsOn G (support y) v := (mem_neighborsOn G _ _ _).mpr ⟨ha.symm, hu⟩
  have h := (Finset.single_le_sum (f := fun w => degreeOn G (support y) w - 1)
    (fun w _ => Nat.zero_le _) huv).trans (hCost v hvS)
  omega

/-- Any nonzero eigenvector for three modulo seven needs at least nine vertices. -/
theorem eigenvector_eq_zero_of_support_card_le_eight (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    (hSmall : (univ.filter fun v => y v ≠ 0).card ≤ 8) : y = 0 := by
  by_contra hy0
  let U := support y
  change U.card ≤ 8 at hSmall
  have hCost (u : V) (hu : u ∈ U) : internalDegreeCost G U u ≤ 0 := by
    have hDef := support_neighbor_defect G hG U hu
    have hInternal : (internalDegreeCost G U u : ℤ) =
        ∑ w ∈ neighborsOn G U u, ((degreeOn G U w : ℤ) - 1) := by
      unfold internalDegreeCost
      push_cast
      apply Finset.sum_congr rfl
      intro w hw
      exact Nat.cast_sub (Nat.succ_le_of_lt
        (degreeOn_pos_on_support G y hy ((mem_neighborsOn G _ _ _).mp hw).2))
    have hExternal : 0 ≤ ∑ w ∈ G.neighborFinset u \ U, ((degreeOn G U w : ℤ) - 2) := by
      apply Finset.sum_nonneg
      intro w hw
      obtain ⟨hadj, hout⟩ := Finset.mem_sdiff.mp hw
      have h := degreeOn_ge_two_outside_support G y hy hu hout (G.mem_neighborFinset u w |>.mp hadj)
      exact sub_nonneg.mpr (by exact_mod_cast h)
    have hCard : (U.card : ℤ) ≤ 8 := by exact_mod_cast hSmall
    rw [← hInternal] at hDef
    exact_mod_cast (show (internalDegreeCost G U u : ℤ) ≤ 0 by linarith)
  have hDegree (u : V) (hu : u ∈ U) : degreeOn G U u = 1 :=
    Nat.le_antisymm (degreeOn_le_of_internal_cost G y hy 0 hCost u hu)
      (Nat.succ_le_of_lt (degreeOn_pos_on_support G y hy hu))
  obtain ⟨u, hu⟩ := support_nonempty y hy0
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hDegree u hu)
  have hvPair := (mem_neighborsOn G U u v).mp (by rw [hv]; simp)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hDegree v hvPair.2)
  have huMem := (mem_neighborsOn G U v u).mpr ⟨hvPair.1.symm, hu⟩
  have huEq : u = w := by simpa [hw] using huMem
  have heU := eigen_sum_on_support G y hy u
  have heV := eigen_sum_on_support G y hy v
  rw [hv, Finset.sum_singleton] at heU
  rw [hw, Finset.sum_singleton, ← huEq] at heV
  have hZero : (8 : K) * y u = 0 := by linear_combination 3 * heU + heV
  exact (mem_support y u).mp hu ((mul_eq_zero.mp hZero).resolve_left (by decide))

private theorem support_sum_eq_zero (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy : adjacencyShift G *ᵥ y = 0) : ∑ u ∈ support y, y u = 0 := by
  have hTotal : (3 : K) * (∑ u ∈ support y, y u) = 14 * (∑ u ∈ support y, y u) := by
    calc
      _ = ∑ u : V, 3 * y u := by
        rw [Finset.mul_sum]
        exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => by
          have h : y u = 0 := by simpa using hu
          rw [h, mul_zero])
      _ = ∑ u : V, ∑ v ∈ neighborsOn G (support y) u, y v := by
        apply Finset.sum_congr rfl
        intro u _
        exact eigen_sum_on_support G y hy u
      _ = 14 * (∑ v ∈ support y, y v) := by
        simp_rw [neighborsOn_eq_filter, Finset.sum_filter]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        simp_rw [G.adj_comm _ v]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
        rw [h, G.card_neighborFinset_eq_degree, hG.regular v]
        norm_num
  have h : (3 - 14 : K) * (∑ u ∈ support y, y u) = 0 := by
    rw [sub_mul, hTotal, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (by decide)

private theorem not_all_values_opposite (y : V → K) (hy : adjacencyShift G *ᵥ y = 0)
    (hy0 : y ≠ 0) (b : ℕ) (hb : b ≤ 4)
    (hCost : ∀ u ∈ support y, internalDegreeCost G (support y) u ≤ b)
    (a : K) (ha : a ≠ 0) (hValues : ∀ u ∈ support y, y u = a ∨ y u = -a) :
    False := by
  let f (u : V) := y u / a
  have hSign (u : V) (hu : u ∈ support y) : f u = 1 ∨ f u = -1 := by
    rcases hValues u hu with h | h
    · left; simp [f, h, ha]
    · right; simp [f, h, ha]
  have hEigen (u : V) : 3 * f u = ∑ v ∈ neighborsOn G (support y) u, f v := by
    simpa only [f, Finset.sum_div, mul_div_assoc] using
      congrArg (fun c : K => c / a) (eigen_sum_on_support G y hy u)
  have hLarge (u : V) (hu : u ∈ support y) : 3 ≤ degreeOn G (support y) u := by
    by_contra! h
    let N := neighborsOn G (support y) u
    have hPos := degreeOn_pos_on_support G y hy hu
    have he := hEigen u
    change 3 * f u = ∑ v ∈ N, f v at he
    rcases (show N.card = 1 ∨ N.card = 2 from by
      change N.card < 3 at h
      change 0 < N.card at hPos
      omega) with hOne | hTwo
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hOne
      have hvS : v ∈ support y := ((mem_neighborsOn G _ _ _).mp (by change v ∈ N; simp [hv])).2
      rw [hv, Finset.sum_singleton] at he
      rcases hSign u hu with hU | hU <;> rcases hSign v hvS with hV | hV <;>
        rw [hU, hV] at he <;> exact (by decide : ¬ _) he
    · obtain ⟨v, w, hvw, hPair⟩ := Finset.card_eq_two.mp hTwo
      have hvS : v ∈ support y := ((mem_neighborsOn G _ _ _).mp (by change v ∈ N; simp [hPair])).2
      have hwS : w ∈ support y := ((mem_neighborsOn G _ _ _).mp (by change w ∈ N; simp [hPair])).2
      rw [hPair, Finset.sum_pair hvw] at he
      rcases hSign u hu with hU | hU <;> rcases hSign v hvS with hV | hV <;>
        rcases hSign w hwS with hW | hW <;> rw [hU, hV, hW] at he <;> exact (by decide : ¬ _) he
  obtain ⟨u, hu⟩ := support_nonempty y hy0
  have hMin := internalDegreeCost_lower G (support y) 2 (fun v hv => by
    have h := hLarge v hv
    omega) u
  have hMax := hCost u hu
  have h := hLarge u hu
  omega

private theorem opposite_value_populations (hG : G.IsSRGWith 99 14 1 2)
    (y : V → K) (hy : adjacencyShift G *ᵥ y = 0) (hy0 : y ≠ 0) (b : ℕ)
    (hSize : (support y).card = 8 + b) (hb : b = 3 ∨ b = 4)
    (hBudget : ∀ u ∈ support y, internalDegreeCost G (support y) u ≤ b ∧
      12 + internalDegreeCost G (support y) u ≤ degreeOn G (support y) u + b + 2 * valueCount y (-y u)) :
    False := by
  let U := support y
  let C := U.image y
  let m := valueCount y
  let d := degreeOn G U
  let I := internalDegreeCost G U
  have hC0 (a : K) (ha : a ∈ C) : a ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_support y v).mp hv
  have hTotal : ∑ a ∈ C, m a = U.card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun _ hv => Finset.mem_image_of_mem y hv)
  have hCardOfMin (n : ℕ) (hn : ∀ v ∈ U, n ≤ m (-y v)) : n * C.card ≤ U.card := by
    have hNeg (a : K) (ha : a ∈ C) : n ≤ m a := by
      by_cases hn0 : n = 0
      · simp [hn0]
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < m (-y v) from by have h := hn v hv; omega)
      obtain ⟨hwU, he⟩ := Finset.mem_filter.mp hw
      simpa [he] using hn w hwU
    calc
      _ = ∑ _a ∈ C, n := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ C, m a := Finset.sum_le_sum hNeg
      _ = _ := hTotal
  have hUpper := degreeOn_le_of_internal_cost G y hy b (fun v hv => (hBudget v hv).1)
  have hLower (v : V) (hv : v ∈ U) : 2 ≤ m (-y v) := by
    have hd := hUpper v hv
    have h := (hBudget v hv).2
    change 12 + I v ≤ d v + b + 2 * m (-y v) at h
    change d v ≤ b + 1 at hd
    omega
  have hCNeg (a : K) (ha : a ∈ C) : -a ∈ C := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < m (-y v) from by have h := hLower v hv; omega)
    exact Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  have hAtLeastFour : 4 ≤ C.card := by
    obtain ⟨u, hu⟩ := support_nonempty y hy0
    let a := y u
    have haC : a ∈ C := Finset.mem_image_of_mem y hu
    have ha := hC0 a haC
    have hbo : ∃ c ∈ C, c ≠ a ∧ c ≠ -a := by
      by_contra! h
      have hVals (v : V) (hv : v ∈ U) : y v = a ∨ y v = -a := by
        by_cases he : y v = a
        · exact Or.inl he
        · exact Or.inr (h (y v) (Finset.mem_image_of_mem y hv) he)
      exact not_all_values_opposite G y hy hy0 b (by omega) (fun v hv => (hBudget v hv).1) a ha hVals
    obtain ⟨c, hc, hca, hcna⟩ := hbo
    have hSub : ({a, -a, c, -c} : Finset K) ⊆ C := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact haC
      · exact hCNeg a haC
      · exact hc
      · exact hCNeg c hc
    have han : a ≠ -a := by
      intro he
      have hh : (2 : K) * a = 0 := by linear_combination he
      exact ha ((mul_eq_zero.mp hh).resolve_left (by decide))
    have hcn : c ≠ -c := by
      intro he
      have hh : (2 : K) * c = 0 := by linear_combination he
      exact hC0 c hc ((mul_eq_zero.mp hh).resolve_left (by decide))
    have hna : -a ≠ -c := by simpa using hca.symm
    have hanc : a ≠ -c := by
      intro h
      apply hcna
      rw [h, neg_neg]
    have hcSub := Finset.card_le_card hSub
    simpa [han, hcn, hca, hcna, hna, hanc, hca.symm, hcna.symm] using hcSub
  have hFour : b = 4 := by
    rcases hb with hThree | hFour
    · exfalso
      have h := hCardOfMin 3 (fun v hv => by
        have hh := (hBudget v hv).2
        have hd := hUpper v hv
        change 12 + I v ≤ d v + b + 2 * m (-y v) at hh
        change d v ≤ b + 1 at hd
        omega)
      change U.card = 8 + b at hSize
      omega
    · exact hFour
  have hTwelve : U.card = 12 := by
    change U.card = 8 + b at hSize
    omega
  have hLeaf : ∃ u ∈ U, d u = 1 := by
    by_contra! h
    have hMin (v : V) (hv : v ∈ U) : 1 ≤ d v - 1 := by
      have hPos := degreeOn_pos_on_support G y hy hv
      change 0 < d v at hPos
      have hNot := h v hv
      omega
    have h := hCardOfMin 4 (fun v hv => by
      have hI := internalDegreeCost_lower G U 1 hMin v
      change 1 * d v ≤ I v at hI
      have hV := (hBudget v hv).2
      change 12 + I v ≤ d v + b + 2 * m (-y v) at hV
      omega)
    omega
  obtain ⟨u, hu, hdu⟩ := hLeaf
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdu
  have hvMem : v ∈ neighborsOn G U u := by simp [hv]
  obtain ⟨huv, hvU⟩ := (mem_neighborsOn G _ _ _).mp hvMem
  let a := y u
  let p := y v
  have ha : a ≠ 0 := (mem_support y u).mp hu
  have hp : p = 3 * a := by
    have h := eigen_sum_on_support G y hy u
    change 3 * a = ∑ w ∈ neighborsOn G U u, y w at h
    rw [hv, Finset.sum_singleton] at h
    exact h.symm
  have hdv : 2 ≤ d v := by
    have hPos := degreeOn_pos_on_support G y hy hvU
    change 0 < d v at hPos
    by_contra! h
    have hMem : u ∈ neighborsOn G U v := (mem_neighborsOn G _ _ _).mpr ⟨huv.symm, hu⟩
    have hOne := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hMem, fun w hw => Finset.card_le_one.mp (show (neighborsOn G U v).card ≤ 1 from by
        change d v ≤ 1
        omega) w hw u hMem⟩
    have he : 3 * p = a := by
      have h := eigen_sum_on_support G y hy v
      change 3 * p = ∑ w ∈ neighborsOn G U v, y w at h
      rwa [hOne, Finset.sum_singleton] at h
    have hz : (8 : K) * a = 0 := by rw [hp] at he; linear_combination he
    exact ha ((mul_eq_zero.mp hz).resolve_left (by decide))
  have haC : a ∈ C := Finset.mem_image_of_mem y hu
  have hpC : p ∈ C := Finset.mem_image_of_mem y hvU
  have hPosA : 2 ≤ m (-a) := hLower u hu
  have hPosP : 2 ≤ m (-p) := hLower v hvU
  have hMinValue (c : K) (hc : c ∈ C) : 2 ≤ m c := by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (hCNeg c hc)
    simpa [he] using hLower w hw
  have hLeafCount : 6 + d v ≤ 2 * m (-a) := by
    have h := (hBudget u hu).2
    change 12 + I u ≤ d u + b + 2 * m (-a) at h
    have hI : I u = d v - 1 := by simp [I, internalDegreeCost, hv, d]
    omega
  have hFourOpp : 4 ≤ m (-a) := by omega
  have hFourDistinct :
      a ≠ -a ∧ p ≠ -p ∧ a ≠ p ∧ a ≠ -p ∧ -a ≠ p ∧ -a ≠ -p := by
    rw [hp]
    have h : ∀ t : K, t ≠ 0 →
        t ≠ -t ∧ 3 * t ≠ -(3 * t) ∧ t ≠ 3 * t ∧ t ≠ -(3 * t) ∧ -t ≠ 3 * t ∧ -t ≠ -(3 * t) := by decide
    exact h a ha
  obtain ⟨haa, hpp, hap, hanp, hnap, hnanp⟩ := hFourDistinct
  let D : Finset K := {p, -p, a, -a}
  have hD : D ⊆ C := by
    intro t ht
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hpC
    · exact hCNeg p hpC
    · exact haC
    · exact hCNeg a haC
  have hRest : (C \ D).card = 0 := by
    have hMin := Finset.sum_le_sum (s := C \ D)
      (f := fun _ => 2) (g := m) (fun c hc => hMinValue c (Finset.mem_sdiff.mp hc).1)
    have hSplit := Finset.sum_sdiff (f := m) hD
    have hFourSum : ∑ c ∈ D, m c = m p + m (-p) + m a + m (-a) := by
      simp [D, haa, hpp, hap.symm, hanp.symm, hnap.symm, hnanp.symm, add_assoc]
    rw [hFourSum, hTotal, hTwelve] at hSplit
    have hmP := hMinValue p hpC
    have hmA := hMinValue a haC
    have hMin' : (C \ D).card * 2 ≤ ∑ c ∈ C \ D, m c := by simpa using hMin
    have hOne : (C \ D).card ≤ 1 := by omega
    by_contra! h
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have hNeg : -c ∈ C \ D := by
      obtain ⟨hcC, hcD⟩ := Finset.mem_sdiff.mp hc
      refine Finset.mem_sdiff.mpr ⟨hCNeg c hcC, ?_⟩
      intro hn
      apply hcD
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      rcases hn with he | he | he | he
      · exact Or.inr (Or.inl (by rw [← he, neg_neg]))
      · exact Or.inl (neg_injective he)
      · exact Or.inr (Or.inr (Or.inr (by rw [← he, neg_neg])))
      · exact Or.inr (Or.inr (Or.inl (neg_injective he)))
    have he := Finset.card_le_one.mp hOne c hc (-c) hNeg
    have hz : (2 : K) * c = 0 := by linear_combination he
    exact hC0 c (Finset.mem_sdiff.mp hc).1 ((mul_eq_zero.mp hz).resolve_left (by decide))
  have hCD : C = D := by
    refine le_antisymm ?_ hD
    intro c hc
    by_contra! h
    exact (Finset.notMem_empty c) (Finset.card_eq_zero.mp hRest ▸ Finset.mem_sdiff.mpr ⟨hc, h⟩)
  have hSumCount : ∑ c ∈ C, (m c : K) * c = 0 := by
    rw [← support_sum_eq_zero G hG y hy]
    calc
      _ = ∑ c ∈ C, ∑ v ∈ U.filter (fun v => y v = c), y v := by
        apply Finset.sum_congr rfl
        intro c _
        rw [show (∑ v ∈ U.filter (fun v => y v = c), y v) =
          ∑ _v ∈ U.filter (fun v => y v = c), c from Finset.sum_congr rfl
            (fun v hv => (Finset.mem_filter.mp hv).2)]
        simp [m, U, nsmul_eq_mul]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem y hv) y
  have hCounts : m p + m (-p) + m a + m (-a) = 12 := by
    rw [hCD, hTwelve] at hTotal
    simpa [D, haa, hpp, hap.symm, hanp.symm, hnap.symm, hnanp.symm, add_assoc] using hTotal
  have hVal : (m p : K) * p + (m (-p) : K) * -p + (m a : K) * a + (m (-a) : K) * -a = 0 := by
    rw [hCD] at hSumCount
    simpa [D, haa, hpp, hap.symm, hanp.symm, hnap.symm, hnanp.symm, add_assoc] using hSumCount
  have hFactor : (3 * (m p : K) - 3 * (m (-p) : K) + (m a : K) - (m (-a) : K)) * a = 0 := by
    calc
      _ = (m p : K) * (3 * a) + (m (-p) : K) * -(3 * a) + (m a : K) * a + (m (-a) : K) * -a := by ring
      _ = 0 := by rw [← hp]; exact hVal
  have hCong := (mul_eq_zero.mp hFactor).resolve_right ha
  have hOnlyTwo : m (-p) = 2 := by
    have hMp := hMinValue p hpC
    have hMa := hMinValue a haC
    by_contra! h
    have hCases :
        (m p = 3 ∧ m (-p) = 3 ∧ m a = 2 ∧ m (-a) = 4) ∨
        (m p = 2 ∧ m (-p) = 4 ∧ m a = 2 ∧ m (-a) = 4) ∨
        (m p = 2 ∧ m (-p) = 3 ∧ m a = 3 ∧ m (-a) = 4) ∨
        (m p = 2 ∧ m (-p) = 3 ∧ m a = 2 ∧ m (-a) = 5) := by omega
    rcases hCases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
      rw [h₁, h₂, h₃, h₄] at hCong <;> exact (by decide : ¬ _) hCong
  have hNeed := (hBudget v hvU).2
  change 12 + I v ≤ d v + b + 2 * m (-p) at hNeed
  let N := neighborsOn G U v
  let leaves := N.filter (fun w => d w = 1)
  have hOther : (N \ leaves).card ≤ I v := by
    calc
      _ = ∑ _w ∈ N \ leaves, 1 := by simp
      _ ≤ ∑ w ∈ N \ leaves, (d w - 1) := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hwN, hwL⟩ := Finset.mem_sdiff.mp hw
        have hPos := degreeOn_pos_on_support G y hy ((mem_neighborsOn G _ _ _).mp hwN).2
        change 0 < d w at hPos
        have hn : d w ≠ 1 := fun hh => hwL (Finset.mem_filter.mpr ⟨hwN, hh⟩)
        omega
      _ ≤ I v := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hLeafSub : leaves ⊆ U.filter (fun w => y w = a) := by
    intro w hw
    obtain ⟨hwN, hwD⟩ := Finset.mem_filter.mp hw
    obtain ⟨hvw, hwU⟩ := (mem_neighborsOn G _ _ _).mp hwN
    have hMem := (mem_neighborsOn G U w v).mpr ⟨hvw.symm, hvU⟩
    have hOne := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hMem, fun q hq => Finset.card_le_one.mp hwD.le q hq v hMem⟩
    have he : (3 : K) * y w = p := by
      have h := eigen_sum_on_support G y hy w
      change 3 * y w = ∑ q ∈ neighborsOn G U w, y q at h
      rwa [hOne, Finset.sum_singleton] at h
    exact Finset.mem_filter.mpr ⟨hwU, mul_left_cancel₀ (by decide : (3 : K) ≠ 0) (he.trans hp)⟩
  have hSum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => d w = 1) N)
  change (N \ leaves).card + leaves.card = d v at hSum
  have hM := Finset.card_le_card hLeafSub
  change leaves.card ≤ m a at hM
  have hMP := hMinValue p hpC
  omega

end Graph

omit [DecidableEq V] in
private theorem eq_of_two_zero_coordinates (y : V → K) (hCard : Fintype.card V ≤ 12)
    (hSize : 11 ≤ (support y).card) {a b : V} (ha : y a = 0) (hb : y b = 0) : a = b := by
  classical
  by_contra hne
  have hSub : ({a, b} : Finset V) ⊆ univ \ support y := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [ha, hb]
  have h := Finset.card_le_card hSub
  rw [card_pair hne, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ] at h
  omega

omit [DecidableEq V] in
/-- Over the field of seven elements, a linear space on twelve rows
with at most one zero per nonzero vector has dimension at most one. -/
theorem finrank_le_one_of_support_ge_eleven (R : Submodule K (V → K))
    (hCard : Fintype.card V ≤ 12)
    (hSupport : ∀ y ∈ R, y ≠ 0 → 11 ≤ (support y).card) : finrank K R ≤ 1 := by
  classical
  by_contra! hRank
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ R, x ≠ (0 : V → K) := by
    by_contra! h
    have hb : R = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro v hv
      simp [h v hv]
    rw [hb, finrank_bot] at hRank
    omega
  obtain ⟨y, hy, hyNot⟩ : ∃ y ∈ R, y ∉ K ∙ x := by
    by_contra! h
    have hs := Submodule.finrank_mono (show R ≤ K ∙ x from h)
    rw [finrank_span_singleton hx0] at hs
    omega
  let word (t : Option K) : V → K := t.elim x (fun a => y - a • x)
  have hWord (t : Option K) : word t ∈ R ∧ word t ≠ 0 := by
    cases t with
    | none => exact ⟨hx, hx0⟩
    | some a =>
      refine ⟨R.sub_mem hy (R.smul_mem a hx), ?_⟩
      intro h
      have hEq : y = a • x := sub_eq_zero.mp h
      apply hyNot
      rw [hEq]
      exact (K ∙ x).smul_mem a (Submodule.subset_span (by simp))
  let zeroAt (v : V) : Option K := if x v = 0 then none else some (y v / x v)
  have hZero (v : V) : word (zeroAt v) v = 0 := by
    by_cases hv : x v = 0
    · simp [word, zeroAt, hv]
    · simp [word, zeroAt, hv]
  have hi : Function.Injective zeroAt := by
    intro a b hab
    exact eq_of_two_zero_coordinates (word (zeroAt a)) hCard
      (hSupport _ (hWord _).1 (hWord _).2) (hZero a) (by rw [hab]; exact hZero b)
  have hSmall := Fintype.card_le_of_injective zeroAt hi
  change Fintype.card V ≤ Fintype.card (Option (ZMod 7)) at hSmall
  rw [Fintype.card_option, ZMod.card] at hSmall
  have hLarge := hSupport x hx hx0
  have hSub := Finset.card_le_card (Finset.subset_univ (support x))
  rw [card_univ] at hSub
  omega

private theorem support_zeroExtend (W : Finset V) (x : ↥W → K) :
    support (zeroExtend W x) = (support x).map (Function.Embedding.subtype (· ∈ W)) := by
  ext v
  rw [mem_support, Finset.mem_map]
  constructor
  · intro hv
    by_cases hw : v ∈ W
    · have h : zeroExtend W x (⟨v, hw⟩ : ↥W).val ≠ 0 := hv
      rw [zeroExtend_apply_coe] at h
      exact ⟨⟨v, hw⟩, (mem_support x _).mpr h, rfl⟩
    · exact (hv (zeroExtend_apply_of_notMem _ _ hw)).elim
  · rintro ⟨w, hw, rfl⟩
    simpa only [Function.Embedding.subtype_apply, zeroExtend_apply_coe] using (mem_support x w).mp hw

section Opposite

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

include hG in
/-- Eight exterior coordinates cannot support a nonzero Schur response. -/
theorem exterior_schur_response_eq_zero_of_support_card_le_eight
    (x : ↥(exterior G z) → K)
    (hSmall : (univ.filter fun u => (exteriorSchur G z *ᵥ x) u ≠ 0).card ≤ 8) :
    exteriorSchur G z *ᵥ x = 0 := by
  let y := exteriorSchur G z *ᵥ x
  have hExt : exteriorShift G z *ᵥ y = 0 := by
    rw [show y = exteriorSchur G z *ᵥ x from rfl, mulVec_mulVec,
      exteriorShift_mul_exteriorSchur G z hG, zero_mulVec]
  have hGlobal := (exterior_eigenvector_iff_zeroExtend G z hG y).mp hExt
  have hCard : (support (zeroExtend (exterior G z) y)).card ≤ 8 := by
    rw [support_zeroExtend, Finset.card_map]
    exact hSmall
  have he := eigenvector_eq_zero_of_support_card_le_eight G hG _ hGlobal hCard
  funext u
  simpa only [zeroExtend_apply_coe, Pi.zero_apply] using congrFun he u.val

set_option maxHeartbeats 1600000 in
/-- The three opposite blocks support no nonzero eigenvector for three
modulo seven. The labels consume enough common-neighbor incidences
to rule out both remaining support sizes. -/
theorem opposite_eigenvector_eq_zero (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : ↥(oppositeRows G hG z {i, j, k}) → K)
    (hy : adjacencyShift G *ᵥ zeroExtend (exterior G z)
      (zeroExtend (oppositeRows G hG z {i, j, k}) y) = 0) : y = 0 := by
  classical
  by_contra hy0
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let x := zeroExtend (exterior G z) (zeroExtend Q y)
  let U := support x
  let e : ↥Q ↪ V := (Function.Embedding.subtype (· ∈ Q)).trans
    (Function.Embedding.subtype (· ∈ exterior G z))
  let P := (univ : Finset ↥Q).map e
  have hSupport : U = (support y).map e := by
    dsimp only [x, e]
    change support (zeroExtend (exterior G z) (zeroExtend Q y)) = _
    rw [support_zeroExtend, support_zeroExtend, Finset.map_map]
  have hSub : U ⊆ P := by
    rw [hSupport]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hP : P.card = 12 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
    exact card_three_triangle_opposite G hG z i j k hij hik hjk
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hx0 : x ≠ 0 := by
    intro h
    apply hy0
    funext q
    have he := congrFun h q.val.val
    change zeroExtend (exterior G z) (zeroExtend Q y) q.val.val = 0 at he
    rwa [zeroExtend_apply_coe, zeroExtend_apply_coe] at he
  let label (a : I × Bool) : V := (selectedLabel G hG z I a).val
  let L := univ.image label
  have hLabelInj : Function.Injective label :=
    Subtype.val_injective.comp (selectedLabel_injective G hG z I)
  have hCardL : L.card = 6 := by
    rw [Finset.card_image_of_injective _ hLabelInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool, hI]
  have hDis : Disjoint U L := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rw [hSupport] at hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv'
    have hAdj : G.Adj z (label a) := fan_adj G (selectedLabel G hG z I a)
    rw [ha] at hAdj
    exact ((mem_exterior G).mp q.val.property).2 hAdj
  have hLabels (v : V) (hv : v ∈ U) : degreeOn G L v = 2 := by
    rw [hSupport] at hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hv
    have hSet : neighborsOn G L q.val.val = (labelsAt G z q.val.val).image Subtype.val := by
      ext w
      rw [mem_neighborsOn]
      constructor
      · rintro ⟨hAdj, hL⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL
        exact Finset.mem_image.mpr ⟨selectedLabel G hG z I a, (mem_labelsAt G z q.val.val _).mpr hAdj, rfl⟩
      · intro h
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        have hAdj := (mem_labelsAt G z q.val.val b).mp hb
        obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q b hb
        exact ⟨hAdj, Finset.mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩
    change (neighborsOn G L q.val.val).card = 2
    rw [hSet, Finset.card_image_of_injective _ Subtype.val_injective, card_labelsAt G z hG]
  have hLower : 11 ≤ U.card :=
    labeled_eigenvector_support_ge_eleven G hG x hx0 hy L hCardL hDis hLabels
  have hUpper := Finset.card_le_card hSub
  let b := U.card - 8
  have hSize : U.card = 8 + b := by omega
  have hb : b = 3 ∨ b = 4 := by omega
  have hDegreeP (a : V) (ha : a ∈ L) : 4 ≤ degreeOn G P a := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    let T : Finset ↥Q := univ.filter (fun q => G.Adj (label c) q.val.val)
    have hMap : T.map e = neighborsOn G P (label c) := by
      ext v
      rw [Finset.mem_map, mem_neighborsOn]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(Finset.mem_filter.mp hq).2, Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨ha, hv⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hv
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    have hCount : (T.card : K) = 4 := by
      have h := oppositeIncidence_row_sum_four G hG z I hI c
      change (∑ q : ↥Q, (if G.Adj (label c) q.val.val then (1 : K) else 0)) = 4 at h
      rw [Finset.sum_boole] at h
      exact h
    have hVal := congrArg ZMod.val hCount
    rw [ZMod.val_natCast] at hVal
    have hT : 4 ≤ T.card := (show 4 = T.card % 7 from hVal.symm).le.trans (Nat.mod_le _ _)
    rw [degreeOn, ← hMap, Finset.card_map]
    exact hT
  let lost := P \ U
  have hLost : lost.card = P.card - U.card := Finset.card_sdiff_of_subset hSub
  have hSplit (a : V) : degreeOn G P a = degreeOn G U a + degreeOn G lost a := by
    have hUnion : neighborsOn G U a ∪ neighborsOn G lost a = neighborsOn G P a := by
      ext v
      simp only [lost, mem_union, mem_neighborsOn, mem_sdiff]
      constructor
      · rintro (⟨ha, hv⟩ | ⟨ha, hv, _⟩)
        · exact ⟨ha, hSub hv⟩
        · exact ⟨ha, hv⟩
      · rintro ⟨ha, hv⟩
        by_cases he : v ∈ U
        · exact Or.inl ⟨ha, he⟩
        · exact Or.inr ⟨ha, hv, he⟩
    have hSep : Disjoint (neighborsOn G U a) (neighborsOn G lost a) := by
      exact Finset.disjoint_left.mpr (fun v hv hw =>
        (Finset.mem_sdiff.mp ((mem_neighborsOn G _ _ _).mp hw).2).2 ((mem_neighborsOn G _ _ _).mp hv).2)
    change (neighborsOn G P a).card = _
    rw [← hUnion, Finset.card_union_of_disjoint hSep]
  have hIsExterior (v : V) (hv : v ∈ P) : v ≠ z := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hv
    exact ((mem_exterior G).mp q.val.property).1.symm
  have hLabelAdj (a : V) (ha : a ∈ L) : G.Adj z a := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact fan_adj G (selectedLabel G hG z I c)
  have hLabelBudget (u : V) (hu : u ∈ U) :
      2 * ((U.card : ℤ) - 8) ≤
        (∑ a ∈ neighborsOn G L u, ((degreeOn G U a : ℤ) - 2)) + (b : ℤ) := by
    obtain ⟨a, c, hac, hPair⟩ := Finset.card_eq_two.mp (hLabels u hu)
    have haMem : a ∈ neighborsOn G L u := by rw [hPair]; simp
    have hcMem : c ∈ neighborsOn G L u := by rw [hPair]; simp
    obtain ⟨hua, haL⟩ := (mem_neighborsOn G _ _ _).mp haMem
    obtain ⟨huc, hcL⟩ := (mem_neighborsOn G _ _ _).mp hcMem
    have hSep : Disjoint (neighborsOn G lost a) (neighborsOn G lost c) := by
      apply Finset.disjoint_left.mpr
      intro v hva hvc
      obtain ⟨hav, hvLost⟩ := (mem_neighborsOn G _ _ _).mp hva
      obtain ⟨hcv, _⟩ := (mem_neighborsOn G _ _ _).mp hvc
      have hCommon : ({z, u, v} : Finset V) ⊆ commons G a c := by
        simp [Finset.insert_subset, mem_commons, (hLabelAdj a haL).symm, (hLabelAdj c hcL).symm,
          hua.symm, huc.symm, hav, hcv]
      have hCard : ({z, u, v} : Finset V).card = 3 := by
        have huz := hIsExterior u (hSub hu)
        have hvz := hIsExterior v (Finset.mem_sdiff.mp hvLost).1
        have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hvLost).2 (h ▸ hu)
        simp [huz.symm, hvz.symm, hvu.symm]
      have hCap : (commons G a c).card ≤ 2 := by
        rw [commons_card]
        by_cases ha : G.Adj a c
        · rw [hG.of_adj a c ha]; decide
        · rw [hG.of_not_adj hac ha]
      have h := (Finset.card_le_card hCommon).trans hCap
      omega
    have hLoss : degreeOn G lost a + degreeOn G lost c ≤ lost.card := by
      rw [← Finset.card_union_of_disjoint hSep]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hDa := hDegreeP a haL
    have hDc := hDegreeP c hcL
    rw [hSplit a] at hDa
    rw [hSplit c] at hDc
    rw [hPair, Finset.sum_pair hac]
    omega
  apply opposite_value_populations G hG x hy hx0 b hSize hb
  exact fun u hu => support_value_budget G hG x hy L hDis hu (hLabels u hu) b (hLabelBudget u hu)

/-- The earlier lower-support bound follows from the exact vanishing. -/
theorem opposite_eigenvector_support_ge_eleven (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : ↥(oppositeRows G hG z {i, j, k}) → K) (hy0 : y ≠ 0)
    (hy : adjacencyShift G *ᵥ zeroExtend (exterior G z)
      (zeroExtend (oppositeRows G hG z {i, j, k}) y) = 0) :
    11 ≤ (univ.filter fun q => y q ≠ 0).card :=
  (hy0 (opposite_eigenvector_eq_zero G hG z i j k hij hik hjk y hy)).elim

/-- The opposite rows that extend to a global eigenvector for three. -/
abbrev oppositeEigenvectorKernel (I : Finset (Fin 7)) :=
  ((adjacencyShift G).submatrix id (fun q : ↥(oppositeRows G hG z I) => q.val.val)).mulVecLin.ker

theorem mem_oppositeEigenvectorKernel_iff (I : Finset (Fin 7))
    (y : ↥(oppositeRows G hG z I) → K) :
    y ∈ oppositeEigenvectorKernel G hG z I ↔
      adjacencyShift G *ᵥ zeroExtend (exterior G z) (zeroExtend (oppositeRows G hG z I) y) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_zeroExtend, mulVec_zeroExtend]
  rfl

theorem opposite_eigenvectorKernel_eq_bot (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    oppositeEigenvectorKernel G hG z {i, j, k} = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  exact opposite_eigenvector_eq_zero G hG z i j k hij hik hjk y
    ((mem_oppositeEigenvectorKernel_iff G hG z {i, j, k} y).mp hy)

theorem opposite_eigenvectorKernel_rank_le_one (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (oppositeEigenvectorKernel G hG z {i, j, k}) ≤ 1 := by
  rw [opposite_eigenvectorKernel_eq_bot G hG z i j k hij hik hjk, finrank_bot]
  decide

/-- The three Schur restrictions leave no independent opposite equation. -/
theorem opposite_schur_residual_eq_zero (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    oppositeResidual G hG z i j k = 0 := by
  apply LinearMap.ext
  intro x
  have h := three_triangle_schur_opposite_residual_eigenvector G hG z i j k hij hik hjk x.val
    (LinearMap.mem_ker.mp x.property.1.1) (LinearMap.mem_ker.mp x.property.1.2)
    (LinearMap.mem_ker.mp x.property.2)
  rw [← exteriorSchurOn_opposite G hG z ({i, j, k} : Finset (Fin 7))] at h
  exact opposite_eigenvector_eq_zero G hG z i j k hij hik hjk _ h

theorem opposite_schur_residual_rank_le_one (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (oppositeResidual G hG z i j k).range ≤ 1 := by
  rw [opposite_schur_residual_eq_zero G hG z i j k hij hik hjk, LinearMap.range_zero, finrank_bot]
  decide

/-- The opposite adjacency vanishes on the common corrected kernel. -/
theorem opposite_response_eq_zero (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    oppositeOnCorrectedKernel G hG z i j k = 0 := by
  apply LinearMap.ext
  intro x
  let S := disjointExterior G z hG {i, j, k}
  let Q := oppositeRows G hG z {i, j, k}
  let y := oppositeAdjacency G hG z {i, j, k} *ᵥ x.val
  have hxC : threeCorrectedWindows G hG z i j k *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
  have h := schur_response_of_corrected_kernel G hG z i j k hij hik hjk x.val hxC
  have hExt : exteriorShift G z *ᵥ zeroExtend Q (-y) = 0 := by
    change exteriorSchur G z *ᵥ zeroExtend S x.val = zeroExtend Q (-y) at h
    rw [← h, mulVec_mulVec, exteriorShift_mul_exteriorSchur G z hG, zero_mulVec]
  have hGlobal := (exterior_eigenvector_iff_zeroExtend G z hG _).mp hExt
  have hNeg := opposite_eigenvector_eq_zero G hG z i j k hij hik hjk (-y) hGlobal
  exact neg_eq_zero.mp hNeg

theorem opposite_response_support_ge_eleven (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : ↥(oppositeRows G hG z {i, j, k}) → K)
    (hy : y ∈ (oppositeOnCorrectedKernel G hG z i j k).range) (hy0 : y ≠ 0) :
    11 ≤ (univ.filter fun q => y q ≠ 0).card := by
  rw [opposite_response_eq_zero G hG z i j k hij hik hjk, LinearMap.range_zero,
    Submodule.mem_bot] at hy
  exact (hy0 hy).elim

theorem opposite_response_rank_le_one (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (oppositeOnCorrectedKernel G hG z i j k).range ≤ 1 := by
  rw [opposite_response_eq_zero G hG z i j k hij hik hjk, LinearMap.range_zero, finrank_bot]
  decide

/-- The rank of the common columns of the corrected exterior is fully
visible in the three windows. -/
theorem threeCorrectedWindows_rank_eq_full (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    (threeCorrectedWindows G hG z i j k).rank =
      ((correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)).rank := by
  have h := threeCorrectedWindows_rank_add_opposite G hG z i j k hij hik hjk
  dsimp only at h ⊢
  change (threeCorrectedWindows G hG z i j k).rank +
    finrank K (oppositeOnCorrectedKernel G hG z i j k).range = _ at h
  rwa [opposite_response_eq_zero G hG z i j k hij hik hjk, LinearMap.range_zero, finrank_bot, add_zero] at h

/-- An exterior Schur image is determined by its coordinates on the
union of the three windows. -/
theorem exteriorSchur_mulVec_eq_zero_of_three_windows (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Outer G z → K)
    (hx : ∀ w : Outer G z, w ∈ disjointExterior G z hG {i, j} ∨
      w ∈ disjointExterior G z hG {i, k} ∨ w ∈ disjointExterior G z hG {j, k} →
      (exteriorSchur G z *ᵥ x) w = 0) :
    exteriorSchur G z *ᵥ x = 0 := by
  let Q := oppositeRows G hG z {i, j, k}
  let y : ↥Q → K := fun q => (exteriorSchur G z *ᵥ x) q.val
  have hExt : exteriorSchur G z *ᵥ x = zeroExtend Q y := by
    funext w
    by_cases hw : w ∈ Q
    · exact (zeroExtend_apply_coe Q y ⟨w, hw⟩).symm
    · rw [zeroExtend_apply_of_notMem _ _ hw]
      exact hx w ((mem_three_windows_or_opposite G hG z i j k hij hik hjk w).resolve_right hw)
  have hEigen : exteriorShift G z *ᵥ zeroExtend Q y = 0 := by
    rw [← hExt, mulVec_mulVec, exteriorShift_mul_exteriorSchur G z hG, zero_mulVec]
  have hGlobal := (exterior_eigenvector_iff_zeroExtend G z hG _).mp hEigen
  rw [hExt, opposite_eigenvector_eq_zero G hG z i j k hij hik hjk y hGlobal]
  simp [zeroExtend]

/-- The principal restriction to the union of three windows retains
the full exterior Schur rank. -/
theorem three_window_union_schur_rank_add (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let W := (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k}) ∪
      disjointExterior G z hG {j, k}
    (exteriorSchurOn G z W W).rank + 14 = (seidel G).rank := by
  intro W
  let f : W → Outer G z := Subtype.val
  let H := exteriorSchur G z
  let C := H.submatrix f id
  have hK : C.mulVecLin.ker = H.mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      apply exteriorSchur_mulVec_eq_zero_of_three_windows G hG z i j k hij hik hjk x
      intro w hw
      have hwW : w ∈ W := by simpa [W, or_assoc] using hw
      exact congrFun hx ⟨w, hwW⟩
    · intro hx
      exact funext (fun w => congrFun hx w.val)
  have hC : C.rank = H.rank := by
    have hc := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hh := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [hK, ← Matrix.rank] at hc
    rw [← Matrix.rank] at hh
    omega
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have hCT : (H.submatrix id f).rank = H.rank := by
    rw [← Matrix.rank_transpose (H.submatrix id f), Matrix.transpose_submatrix, hSym]
    exact hC
  have hGe := symmetric_principal_rank_bound H hSym f
  have hLe := Matrix.rank_submatrix_le H f f
  have hTotal : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  change (H.submatrix f f).rank + 14 = (seidel G).rank
  omega

/-- Values on any two distinct opposite rows determine the entire
response on the common kernel. -/
theorem opposite_response_two_rows_injective (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : ↥(oppositeRows G hG z {i, j, k})) (hab : a ≠ b) :
    Function.Injective
      (fun y : (oppositeOnCorrectedKernel G hG z i j k).range => (y.val a, y.val b)) := by
  let R := (oppositeOnCorrectedKernel G hG z i j k).range
  intro y y' h
  apply Subtype.ext
  by_contra hne
  have hMem : y.val - y'.val ∈ R := R.sub_mem y.property y'.property
  have hMin := opposite_response_support_ge_eleven G hG z i j k hij hik hjk
    (y.val - y'.val) hMem (sub_ne_zero.mpr hne)
  have hCard : Fintype.card (↥(oppositeRows G hG z {i, j, k})) ≤ 12 := by
    rw [Fintype.card_coe]
    exact (card_three_triangle_opposite G hG z i j k hij hik hjk).le
  exact hab (eq_of_two_zero_coordinates (y.val - y'.val) hCard hMin
    (sub_eq_zero.mpr (congrArg Prod.fst h)) (sub_eq_zero.mpr (congrArg Prod.snd h)))

end Opposite

end

end FloodAsymmetryOppositeSupport

end

section

/-!
# Common directions orthogonal to the block indicators

A direction of the common kernel that has an independent exterior image
and is orthogonal to the block indicators spends two ranks, even after
restricting the residual form to the indicators.
-/

namespace FloodAsymmetryCommonKernel

open Finset Matrix Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeWindowGrams
open FloodAsymmetryBalancedWindows FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeSupport
open FloodAsymmetryWindowBalance FloodAsymmetryWindowLabelRanks

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Isotropic directions orthogonal to a family use two ranks per
independent image, in addition to the rank of the family's Gram. -/
theorem compression_rank_add_twice_orthogonal_images {O I J : Type*}
    [Fintype O] [Fintype I] [Fintype J] (R : Matrix O O K) (hSym : Rᵀ = R)
    (U : Matrix O I K) (Y : Matrix O J K)
    (hOrth : Uᵀ * (R * Y) = 0) (hIso : Yᵀ * (R * Y) = 0) :
    (Uᵀ * (R * U)).rank + 2 * (R * Y).rank ≤ R.rank := by
  let P := fromCols U Y
  let A := Uᵀ * (R * U)
  let C := Pᵀ * (R * P)
  have hOrth' : Yᵀ * (R * U) = 0 := by
    have h := congrArg transpose hOrth
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hSym, Matrix.mul_assoc] using h
  have hC : C = fromBlocks A 0 0 0 := by
    dsimp only [C, P, A]
    rw [transpose_fromCols, mul_fromCols, fromRows_mul_fromCols, hOrth, hOrth', hIso]
  have hImages : (R * Y).mulVecLin.range ≤
      ((R * P).mulVecLin.domRestrict C.mulVecLin.ker).range := by
    rintro _ ⟨y, rfl⟩
    let w : I ⊕ J → K := Sum.elim (fun _ => 0) y
    have hw : w ∈ C.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      change C *ᵥ w = 0
      rw [hC, fromBlocks_mulVec]
      funext b
      cases b <;> simp [w, show (fun _ : I => (0 : K)) = (0 : I → K) from rfl]
    refine ⟨⟨w, hw⟩, ?_⟩
    change (R * P) *ᵥ w = (R * Y) *ᵥ y
    rw [show P = fromCols U Y from rfl, mul_fromCols, fromCols_mulVec]
    change (R * U) *ᵥ (0 : I → K) + (R * Y) *ᵥ y = _
    rw [mulVec_zero, zero_add]
  have hd := Submodule.finrank_mono hImages
  have hb := symmetric_compression_rank_with_kernel_failures R hSym P
  change C.rank + 2 * finrank K ((R * P).mulVecLin.domRestrict C.mulVecLin.ker).range ≤ R.rank at hb
  have hCR : C.rank = A.rank := by rw [hC, rank_block_diagonal, rank_zero, add_zero]
  rw [hCR] at hb
  change (R * Y).rank ≤ _ at hd
  change A.rank + 2 * (R * Y).rank ≤ R.rank
  omega

/-- A nonzero isotropic response orthogonal to the projected contacts
of a sixteen-site grid leaves at most seven ranks in the contact Gram. -/
theorem grid_contact_gram_rank_le_seven_of_response {Q I : Type*}
    [Fintype Q] [Fintype I] (R : Matrix Q Q K) (hSym : Rᵀ = R)
    (hGrid : R.rank ≤ 9) (U : Matrix Q I K) (Y : Matrix Q (Fin 1) K)
    (hOrth : Uᵀ * (R * Y) = 0) (hIso : Yᵀ * (R * Y) = 0)
    (hResponse : 0 < (R * Y).rank) :
    (Uᵀ * (R * U)).rank ≤ 7 := by
  have h := compression_rank_add_twice_orthogonal_images R hSym U Y hOrth hIso
  omega

private def columnSelection {O S : Type*} [DecidableEq O] (f : S → O) : Matrix O S K :=
  (1 : Matrix O O K).submatrix id f

private theorem mul_columnSelection {O S V : Type*} [Fintype O] [DecidableEq O]
    (M : Matrix V O K) (f : S → O) : M * columnSelection f = M.submatrix id f := by
  change M.submatrix id id * (1 : Matrix O O K).submatrix id f = _
  rw [← Matrix.submatrix_mul _ _ id id f Function.bijective_id, Matrix.mul_one]

private theorem columnSelection_transpose_mul {O S V : Type*} [Fintype O] [DecidableEq O]
    (M : Matrix O V K) (f : S → O) : (columnSelection f)ᵀ * M = M.submatrix f id := by
  simp only [columnSelection, transpose_submatrix, transpose_one]
  change (1 : Matrix O O K).submatrix f id * M.submatrix id id = _
  rw [← Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.one_mul]

/-- A basis of a subspace, written as matrix columns, gives the
same image rank as restriction to that subspace. -/
private theorem exists_restriction_matrix {S : Type*} [Fintype S] (L : Submodule K (S → K)) :
    ∃ Z : Matrix S (Fin (finrank K L)) K, Z.mulVecLin.range = L := by
  let b := Module.finBasis K L
  let Z : Matrix S (Fin (finrank K L)) K := of (fun s j => (b j).val s)
  have hZ (x : Fin (finrank K L) → K) : Z *ᵥ x = (b.equivFun.symm x).val := by
    funext s
    simp only [mulVec, dotProduct, Z, of_apply, Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨Z, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, hZ]
    exact (b.equivFun.symm x).property
  · intro x hx
    have hm := hZ (b.equivFun ⟨x, hx⟩)
    rw [LinearEquiv.symm_apply_apply] at hm
    exact ⟨_, hm⟩

/-- The rank of the projected block Gram, the principal system and
the visible common kernel fit in the rank of the original form. -/
theorem principal_residual_block_rank_add_visible_kernel {O S J A V : Type*}
    [Fintype O] [Fintype S] [Fintype J] [Fintype A] [Fintype V]
    (M : Matrix O O K) (hSym : Mᵀ = M) (s : S → O) (j : J → S) (v : V → O)
    (U : Matrix O A K) (X : Matrix J O K)
    (hSolve : M.submatrix (s ∘ j) (s ∘ j) * X = M.submatrix (s ∘ j) id) :
    let C := M.submatrix s s
    let B := M.submatrix id s
    let L := C.mulVecLin.ker ⊓ (Uᵀ * B).mulVecLin.ker
    let d := finrank K ((M.submatrix v s).mulVecLin.domRestrict L).range
    let R := M - Xᵀ * M.submatrix (s ∘ j) id
    (M.submatrix (s ∘ j) (s ∘ j)).rank + (Uᵀ * (R * U)).rank + 2 * d ≤ M.rank := by
  classical
  intro C B L
  dsimp only
  let P := M.submatrix (s ∘ j) id
  let R := M - Xᵀ * P
  let E := columnSelection s
  obtain ⟨Z, hZ⟩ := exists_restriction_matrix L
  let Y := E * Z
  have hC : C * Z = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : Z.mulVecLin x ∈ L := hZ.le (LinearMap.mem_range_self Z.mulVecLin x)
    rw [← mulVec_mulVec, zero_mulVec]
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).1
  have hB : (Uᵀ * B) * Z = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : Z.mulVecLin x ∈ L := hZ.le (LinearMap.mem_range_self Z.mulVecLin x)
    rw [← mulVec_mulVec, zero_mulVec]
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2
  have hP : P * Y = 0 := by
    change P * (E * Z) = 0
    have hProd : C.submatrix j id * Z = (C * Z).submatrix j id :=
      (Matrix.submatrix_mul C Z j id id Function.bijective_id).symm
    rw [← Matrix.mul_assoc, mul_columnSelection, show P.submatrix id s = C.submatrix j id from rfl,
      hProd, hC]
    rfl
  have hMY : M * Y = B * Z := by
    change M * (E * Z) = _
    rw [← Matrix.mul_assoc, mul_columnSelection]
  have hR : R * Y = B * Z := by
    change (M - Xᵀ * P) * Y = _
    rw [Matrix.sub_mul, Matrix.mul_assoc, hP, Matrix.mul_zero, sub_zero, hMY]
  have hOrth : Uᵀ * (R * Y) = 0 := by rw [hR, ← Matrix.mul_assoc, hB]
  have hIso : Yᵀ * (R * Y) = 0 := by
    change (E * Z)ᵀ * (R * Y) = 0
    rw [hR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ B Z,
      columnSelection_transpose_mul, show B.submatrix s id = C from rfl, hC, Matrix.mul_zero]
  have hVisible : finrank K ((M.submatrix v s).mulVecLin.domRestrict L).range ≤ (R * Y).rank := by
    have hRange : ((M.submatrix v s).mulVecLin.domRestrict L).range = ((M.submatrix v s) * Z).mulVecLin.range := by
      rw [mulVecLin_mul, LinearMap.range_comp, hZ, ← LinearMap.range_domRestrict]
    rw [hRange, hR]
    change ((M.submatrix v s) * Z).rank ≤ (B * Z).rank
    have hProd : M.submatrix v s * Z = (B * Z).submatrix v id :=
      (Matrix.submatrix_mul B Z v id id Function.bijective_id).symm
    rw [hProd]
    exact rank_submatrix_le _ _ _
  have hRS : Rᵀ = R := principal_residual_symmetric M hSym (s ∘ j) X hSolve
  have hResid := compression_rank_add_twice_orthogonal_images R hRS U Y hOrth hIso
  have hTotal := principal_residual_rank_budget M hSym (s ∘ j) X hSolve
  change (M.submatrix (s ∘ j) (s ∘ j)).rank + R.rank ≤ _ at hTotal
  change (M.submatrix (s ∘ j) (s ∘ j)).rank + (Uᵀ * (R * U)).rank +
    2 * finrank K ((M.submatrix v s).mulVecLin.domRestrict L).range ≤ _
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- The common vectors whose image is orthogonal to both the
common exterior and the block indicators. -/
def commonBlockKernel (i j k : Fin 7) :=
  let H := exteriorSchur G z
  let S := disjointExterior G z hG {i, j, k}
  let s := (Subtype.val : ↥S → Outer G z)
  (H.submatrix s s).mulVecLin.ker ⊓
    ((pairBlockMatrix G hG z)ᵀ * H.submatrix id s).mulVecLin.ker

abbrev visibleExterior (i j k : Fin 7) : Finset (Outer G z) :=
  disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k} ∪ disjointExterior G z hG {j, k}

/-- The common-kernel image rank certified by the rows covered
by the three windows. -/
def visibleCommonBlockRank (i j k : Fin 7) : ℕ :=
  let S := disjointExterior G z hG {i, j, k}
  let W := visibleExterior G hG z i j k
  let E := (exteriorSchur G z).submatrix (Subtype.val : ↥W → Outer G z) (Subtype.val : ↥S → Outer G z)
  finrank K (E.mulVecLin.domRestrict (commonBlockKernel G hG z i j k)).range

private theorem disjointExterior_mono_omitted {I J : Finset (Fin 7)} (hJI : J ⊆ I) :
    disjointExterior G z hG I ⊆ disjointExterior G z hG J := by
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.mono_right hJI⟩

/-- The three windows see every direction in the common-column image. -/
theorem visible_column_ker_eq_full (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let H := exteriorSchur G z
    let S := disjointExterior G z hG {i, j, k}
    let W := visibleExterior G hG z i j k
    let s := (Subtype.val : ↥S → Outer G z)
    (H.submatrix (Subtype.val : ↥W → Outer G z) s).mulVecLin.ker =
      (H.submatrix id s).mulVecLin.ker := by
  intro H S W s
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    change H.submatrix id Subtype.val *ᵥ x = 0
    rw [← mulVec_zeroExtend H S]
    apply exteriorSchur_mulVec_eq_zero_of_three_windows G hG z i j k hij hik hjk
    intro w hw
    rw [mulVec_zeroExtend]
    have hw' : w ∈ W := by simpa [W, visibleExterior, or_assoc] using hw
    exact congrFun hx (⟨w, hw'⟩ : ↥W)
  · intro hx
    exact funext (fun w => congrFun hx w.val)

/-- Every visible kernel vector satisfies the principal and
block-orthogonality equations. -/
theorem visible_column_ker_le_commonBlockKernel (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let W := visibleExterior G hG z i j k
    ((exteriorSchur G z).submatrix (Subtype.val : ↥W → Outer G z)
      (Subtype.val : ↥S → Outer G z)).mulVecLin.ker ≤ commonBlockKernel G hG z i j k := by
  dsimp only
  rw [visible_column_ker_eq_full G hG z i j k hij hik hjk]
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  rw [Matrix.mulVecLin_apply] at h
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact LinearMap.mem_ker.mpr (funext fun w => congrFun h w.val)
  · apply LinearMap.mem_ker.mpr
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, h, mulVec_zero]

/-- The visible common-kernel rank is the difference of two ranks
on the same twenty-four columns. -/
theorem visibleCommonBlockRank_add_constraint_rank (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let H := exteriorSchur G z
    let S := disjointExterior G z hG {i, j, k}
    let W := visibleExterior G hG z i j k
    let s := (Subtype.val : ↥S → Outer G z)
    let D := fromRows (H.submatrix s s) ((pairBlockMatrix G hG z)ᵀ * H.submatrix id s)
    D.rank + visibleCommonBlockRank G hG z i j k =
      (H.submatrix (Subtype.val : ↥W → Outer G z) s).rank := by
  intro H S W s
  dsimp only
  let A := H.submatrix s s
  let B := (pairBlockMatrix G hG z)ᵀ * H.submatrix id s
  let D := fromRows A B
  let E := H.submatrix (Subtype.val : ↥W → Outer G z) s
  have hD : D.mulVecLin.ker = commonBlockKernel G hG z i j k := by
    ext x
    exact fromRows_mulVec_zero_iff A B x
  have hLe : E.mulVecLin.ker ≤ D.mulVecLin.ker := by
    rw [hD]
    exact visible_column_ker_le_commonBlockKernel G hG z i j k hij hik hjk
  have h := rank_add_restricted_range_eq D E E (inf_eq_right.mpr hLe).symm
  rw [hD] at h
  exact h

/-- The visible part of the common kernel is charged to the rank
budget for the block Gram alongside the principal minor. -/
theorem block_gram_rank_budget_with_visible_common_kernel (i j k : Fin 7)
    {J : Type*} [Fintype J] (common : J → ↥(disjointExterior G z hG {i, j, k}))
    (X : Matrix J (Outer G z) K) :
    let H := exteriorSchur G z
    let f := fun a => (common a).val
    let R := H - Xᵀ * H.submatrix f id
    H.submatrix f f * X = H.submatrix f id →
    14 + (H.submatrix f f).rank + (pairBlockGram G hG z R).rank + 2 * visibleCommonBlockRank G hG z i j k ≤
      (seidel G).rank := by
  dsimp only
  intro hSolve
  let H := exteriorSchur G z
  let S := disjointExterior G z hG {i, j, k}
  let W := visibleExterior G hG z i j k
  let s := (Subtype.val : ↥S → Outer G z)
  let v := (Subtype.val : ↥W → Outer G z)
  let f := s ∘ common
  let R := H - Xᵀ * H.submatrix f id
  let U := pairBlockMatrix G hG z
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have h :=
    principal_residual_block_rank_add_visible_kernel H hSym s common v U X hSolve
  change (H.submatrix f f).rank + (pairBlockGram G hG z R).rank + 2 * visibleCommonBlockRank G hG z i j k ≤ H.rank at h
  have hExt : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  change 14 + (H.submatrix f f).rank + (pairBlockGram G hG z R).rank + 2 * visibleCommonBlockRank G hG z i j k ≤ _
  omega

/-- At Seidel rank at most thirty-six, the comparison of the three
windows applies as soon as the minor and the visible common kernel
together use nineteen ranks. -/
theorem all_block_grams_from_visible_common_kernel_at_rank36
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {J : Type*} [Fintype J] (common : J → ↥(disjointExterior G z hG {i, j, k}))
    (X : Matrix J (Outer G z) K) (hRank : (seidel G).rank ≤ 36) :
    let H := exteriorSchur G z
    let f := fun a => (common a).val
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let R := H - Xᵀ * H.submatrix f id
    19 ≤ (H.submatrix f f).rank + 2 * visibleCommonBlockRank G hG z i j k →
    H.submatrix f f * X = H.submatrix f id →
    residual_zero_on_blocks G hG z R (insert i F) →
    residual_zero_on_blocks G hG z R (insert j F) →
    residual_zero_on_blocks G hG z R (insert k F) →
    residual_zero_on_blocks G hG z R univ := by
  dsimp only
  intro hSize hSolve
  let H := exteriorSchur G z
  let f := fun a => (common a).val
  let R := H - Xᵀ * H.submatrix f id
  have hSym : Hᵀ = H := exteriorSchur_transpose G z
  have hRS : Rᵀ = R := principal_residual_symmetric H hSym f X hSolve
  have hFan : R * (fanIncidence G z)ᵀ = 0 := principal_residual_annihilates H f X _
    (exteriorSchur_mul_fanIncidence_transpose G z hG)
  have hBound := block_gram_rank_budget_with_visible_common_kernel G hG z i j k common X hSolve
  have hBlock : (pairBlockGram G hG z R).rank ≤ 3 := by
    change 14 + (H.submatrix f f).rank + (pairBlockGram G hG z R).rank + 2 * visibleCommonBlockRank G hG z i j k ≤ _ at hBound
    change 19 ≤ (H.submatrix f f).rank + 2 * visibleCommonBlockRank G hG z i j k at hSize
    omega
  exact residual_zero_on_all_blocks_of_small_block_gram G hG z R hRS hFan hBlock i j k hij hik hjk

/-- The rank-one diagonal relation also holds when common isotropic
directions use part of the budget. -/
theorem residual_diagonal_relation_from_visible_common_kernel_at_rank36
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {J : Type*} [Fintype J] (common : J → ↥(disjointExterior G z hG {i, j, k}))
    (X : Matrix J (Outer G z) K) (hRank : (seidel G).rank ≤ 36)
    (a : ↥((univ : Finset (Fin 7)) \ {i, j, k})) :
    let H := exteriorSchur G z
    let f := fun b => (common b).val
    let F := (univ : Finset (Fin 7)) \ {i, j, k}
    let R := H - Xᵀ * H.submatrix f id
    let q := pairBlockIndicator G hG z
    let u := q i a.val
    let v := q j a.val
    let w := q k a.val + ∑ b ∈ F, q a.val b
    21 ≤ (H.submatrix f f).rank + 2 * visibleCommonBlockRank G hG z i j k →
    H.submatrix f f * X = H.submatrix f id →
    ((w ⬝ᵥ (R *ᵥ w)) - (u ⬝ᵥ (R *ᵥ u)) - (v ⬝ᵥ (R *ᵥ v))) ^ 2 =
      4 * (u ⬝ᵥ (R *ᵥ u)) * (v ⬝ᵥ (R *ᵥ v)) := by
  dsimp only
  intro hSize hSolve
  let H := exteriorSchur G z
  let f := fun b => (common b).val
  let R := H - Xᵀ * H.submatrix f id
  have hRS : Rᵀ = R := principal_residual_symmetric H (exteriorSchur_transpose G z) f X hSolve
  have hFan : R * (fanIncidence G z)ᵀ = 0 := principal_residual_annihilates H f X _
    (exteriorSchur_mul_fanIncidence_transpose G z hG)
  have hBound := block_gram_rank_budget_with_visible_common_kernel G hG z i j k common X hSolve
  have hBlock : (pairBlockGram G hG z R).rank ≤ 1 := by
    change 14 + (H.submatrix f f).rank + (pairBlockGram G hG z R).rank +
      2 * visibleCommonBlockRank G hG z i j k ≤ _ at hBound
    change 21 ≤ (H.submatrix f f).rank + 2 * visibleCommonBlockRank G hG z i j k at hSize
    omega
  exact residual_diagonal_relation_of_small_block_gram G hG z R hRS hFan hBlock i j k hij hik hjk a.val

set_option maxHeartbeats 900000 in
/-- When the common principal rank is at most one below the full
exterior rank, one of the three individual windows has full Schur rank. -/
theorem one_window_full_schur_rank_of_common_principal_rank
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let E (F : Finset (Fin 7)) := exteriorSchurOn G z (disjointExterior G z hG F) (disjointExterior G z hG F)
    (seidel G).rank ≤ 15 + (exteriorSchurOn G z S S).rank →
    (E {i, j}).rank + 14 = (seidel G).rank ∨
      (E {i, k}).rank + 14 = (seidel G).rank ∨ (E {j, k}).rank + 14 = (seidel G).rank := by
  dsimp only
  intro hRank
  by_contra! hNot
  let H := exteriorSchur G z
  let S := disjointExterior G z hG {i, j, k}
  let W := visibleExterior G hG z i j k
  let C (T : Finset (Outer G z)) := H.submatrix id (Subtype.val : ↥T → Outer G z)
  let P (T : Finset (Outer G z)) := exteriorSchurOn G z T T
  let span (T : Finset (Outer G z)) := (C T).mulVecLin.range
  have hRankH : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  have hRankP (T : Finset (Outer G z)) : (P T).rank ≤ H.rank := Matrix.rank_submatrix_le _ _ _
  have hRankSpan (T : Finset (Outer G z)) (hT : (seidel G).rank ≤ 15 + (P T).rank) :
      finrank K (span T) = (P T).rank := by
    have hKer := exteriorSchur_principal_kernel_eq_columns G z hG (Subtype.val : ↥T → Outer G z) hT
    change (P T).mulVecLin.ker = (C T).mulVecLin.ker at hKer
    have hP := LinearMap.finrank_range_add_finrank_ker (P T).mulVecLin
    have hC := LinearMap.finrank_range_add_finrank_ker (C T).mulVecLin
    rw [hKer, ← Matrix.rank] at hP
    change finrank K (span T) + _ = _ at hC
    exact Nat.add_right_cancel (hC.trans hP.symm)
  have hSpanOfWindow (F : Finset (Fin 7)) (hF : F ⊆ {i, j, k})
      (hNot : (P (disjointExterior G z hG F)).rank + 14 ≠ (seidel G).rank) :
      span (disjointExterior G z hG F) ≤ span S := by
    let T := disjointExterior G z hG F
    have hST : S ⊆ T := disjointExterior_mono_omitted G hG z hF
    let f : ↥S → ↥T := fun w => ⟨w.val, hST w.property⟩
    have hLe : (P S).rank ≤ (P T).rank := Matrix.rank_submatrix_le (P T) f f
    have hUp := hRankP T
    have ht : (P S).rank = (P T).rank := by
      change (seidel G).rank ≤ 15 + (P S).rank at hRank
      change (P T).rank + 14 ≠ (seidel G).rank at hNot
      omega
    have hSpanST : span S ≤ span T := by
      dsimp only [span]
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨w, rfl⟩
      refine ⟨f w, ?_⟩
      change H.col w.val = H.col w.val
      rfl
    have hS := hRankSpan S hRank
    have hT := hRankSpan T (by rw [← ht]; exact hRank)
    exact (Submodule.eq_of_le_of_finrank_le hSpanST (by omega)).ge
  have h₁ := hSpanOfWindow {i, j} (by simp) hNot.1
  have h₂ := hSpanOfWindow {i, k} (by simp) hNot.2.1
  have h₃ := hSpanOfWindow {j, k} (by simp) hNot.2.2
  have hW : span W ≤ span S := by
    have hColumn (T : Finset (Outer G z)) (w : Outer G z) (hw : w ∈ T) : H.col w ∈ span T := by
      change H.col w ∈ (C T).mulVecLin.range
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    change (C W).mulVecLin.range ≤ span S
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    have hw : w.val ∈ disjointExterior G z hG {i, j} ∨ w.val ∈ disjointExterior G z hG {i, k} ∨
        w.val ∈ disjointExterior G z hG {j, k} := by
      simpa [W, visibleExterior, or_assoc] using w.property
    rcases hw with hw | hw | hw
    · exact h₁ (hColumn _ _ hw)
    · exact h₂ (hColumn _ _ hw)
    · exact h₃ (hColumn _ _ hw)
  have hBound := Submodule.finrank_mono hW
  rw [hRankSpan S hRank] at hBound
  change (C W).rank ≤ (P S).rank at hBound
  have hPW : (P W).rank ≤ (C W).rank := Matrix.rank_submatrix_le (C W) Subtype.val id
  have hEqual : (P W).rank + 14 = (seidel G).rank :=
    three_window_union_schur_rank_add G hG z i j k hij hik hjk
  have hStrict : (P S).rank ≤ (P (disjointExterior G z hG {i, j})).rank := by
    let f : ↥S → ↥(disjointExterior G z hG {i, j}) := fun w =>
      ⟨w.val, disjointExterior_mono_omitted G hG z (by simp) w.property⟩
    exact Matrix.rank_submatrix_le (P (disjointExterior G z hG {i, j})) f f
  have hUp := hRankP (disjointExterior G z hG {i, j})
  have hNe := hNot.1
  change (P (disjointExterior G z hG {i, j})).rank + 14 ≠ (seidel G).rank at hNe
  omega

/-- Exterior Schur images vanishing on a specified set of rows. -/
def exteriorVanishingOn (W : Finset (Outer G z)) :
    Submodule K (exteriorSchur G z).mulVecLin.range :=
  ((LinearMap.funLeft K K (Subtype.val : ↥W → Outer G z)).domRestrict
    (exteriorSchur G z).mulVecLin.range).ker

private theorem mem_exteriorVanishingOn (W : Finset (Outer G z)) (y : (exteriorSchur G z).mulVecLin.range) :
    y ∈ exteriorVanishingOn G z W ↔ ∀ u ∈ W, y.val u = 0 := by
  rw [exteriorVanishingOn, LinearMap.mem_ker]
  exact ⟨fun h u hu => congrFun h (⟨u, hu⟩ : ↥W), fun h => funext fun u => h u.val u.property⟩

private theorem exteriorVanishingOn_anti {S W : Finset (Outer G z)} (hSW : S ⊆ W) :
    exteriorVanishingOn G z W ≤ exteriorVanishingOn G z S := by
  intro y hy
  exact (mem_exteriorVanishingOn G z S y).mpr
    (fun u hu => (mem_exteriorVanishingOn G z W y).mp hy u (hSW hu))

include hG in
/-- When only two vertices of a given label can contribute to a Schur
response, their sum vanishes. -/
theorem exterior_response_pair_sum_zero
    (y : (exteriorSchur G z).mulVecLin.range) (a : Fan G z) {u v : Outer G z}
    (hne : u ≠ v) (hu : a ∈ labelsAt G z u.val) (hv : a ∈ labelsAt G z v.val)
    (hOther : ∀ w : Outer G z, w ≠ u → w ≠ v → a ∈ labelsAt G z w.val → y.val w = 0) :
    y.val u + y.val v = 0 := by
  obtain ⟨x, hx⟩ := y.property
  have hBalance : fanIncidence G z *ᵥ y.val = 0 := by
    change exteriorSchur G z *ᵥ x = y.val at hx
    rw [← hx, mulVec_mulVec, fanIncidence_mul_exteriorSchur G z hG, zero_mulVec]
  have hSum := congrFun hBalance a
  change (∑ w : Outer G z, fanIncidence G z a w * y.val w) = 0 at hSum
  have hCut := Finset.sum_subset (s₁ := ({u, v} : Finset (Outer G z)))
    (f := fun w => fanIncidence G z a w * y.val w) (Finset.subset_univ _)
    (fun w _ hw => by
      have hwu : w ≠ u := fun h => hw (by simp [h])
      have hwv : w ≠ v := fun h => hw (by simp [h])
      rw [fanIncidence_entry]
      split_ifs with ha
      · rw [hOther w hwu hwv ha, mul_zero]
      · exact zero_mul _)
  rw [← hCut, Finset.sum_pair hne, fanIncidence_entry, fanIncidence_entry,
    if_pos hu, if_pos hv, one_mul, one_mul] at hSum
  exact hSum

abbrev exteriorSchurRowRank (W : Finset (Outer G z)) : ℕ :=
  ((exteriorSchur G z).submatrix (Subtype.val : ↥W → Outer G z) id).rank

/-- The common full-column rank used by the pair bounds is measurable
using only the rows of the three original restrictions of Schur. -/
theorem common_row_rank_eq_visible_column_rank (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let W := visibleExterior G hG z i j k
    exteriorSchurRowRank G z S =
      ((exteriorSchur G z).submatrix (Subtype.val : ↥W → Outer G z)
        (Subtype.val : ↥S → Outer G z)).rank := by
  intro S W
  let H := exteriorSchur G z
  let s := (Subtype.val : ↥S → Outer G z)
  let A := H.submatrix id s
  let B := H.submatrix (Subtype.val : ↥W → Outer G z) s
  have hK : B.mulVecLin.ker = A.mulVecLin.ker := visible_column_ker_eq_full G hG z i j k hij hik hjk
  have hRows : exteriorSchurRowRank G z S = A.rank := by
    change (H.submatrix s id).rank = A.rank
    rw [← Matrix.rank_transpose (H.submatrix s id), Matrix.transpose_submatrix,
      exteriorSchur_transpose G z]
  exact hRows.trans (matrix_rank_eq_of_ker_eq B A hK).symm

theorem exteriorSchurRowRank_add_vanishing (W : Finset (Outer G z)) :
    exteriorSchurRowRank G z W + finrank K (exteriorVanishingOn G z W) =
      (exteriorSchur G z).rank := by
  let H := exteriorSchur G z
  let p := LinearMap.funLeft K K (Subtype.val : ↥W → Outer G z)
  have hComp : p.comp H.mulVecLin = (H.submatrix (Subtype.val : ↥W → Outer G z) id).mulVecLin := rfl
  have hRange : (p.domRestrict H.mulVecLin.range).range =
      (H.submatrix (Subtype.val : ↥W → Outer G z) id).mulVecLin.range := by
    rw [← hComp, LinearMap.range_comp]
    exact LinearMap.range_domRestrict _ _
  have h := LinearMap.finrank_range_add_finrank_ker (p.domRestrict H.mulVecLin.range)
  rw [hRange, ← Matrix.rank, ← Matrix.rank] at h
  exact h

private theorem exteriorVanishingOn_eq_zero_of_three_windows (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : (exteriorSchur G z).mulVecLin.range)
    (hy : ∀ u ∈ visibleExterior G hG z i j k, y.val u = 0) : y = 0 := by
  obtain ⟨x, hx⟩ := y.property
  apply Subtype.ext
  rw [← hx]
  apply exteriorSchur_mulVec_eq_zero_of_three_windows G hG z i j k hij hik hjk
  intro u hu
  rw [Matrix.mulVecLin_apply] at hx
  rw [hx]
  exact hy u (by simpa [visibleExterior, or_assoc] using hu)

set_option maxHeartbeats 1100000 in
/-- The three losses add inside any Schur-response subspace containing them. -/
theorem two_window_rank_losses_le_subspace (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    ∀ Z : Submodule K (exteriorSchur G z).mulVecLin.range,
    exteriorVanishingOn G z (W₁ ∪ W₂) ≤ Z →
    exteriorVanishingOn G z (W₁ ∪ W₃) ≤ Z →
    exteriorVanishingOn G z (W₂ ∪ W₃) ≤ Z →
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₂)) +
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₃)) +
      finrank K (exteriorVanishingOn G z (W₂ ∪ W₃)) ≤ finrank K Z := by
  dsimp only
  intro Z hZ₁ hZ₂ hZ₃
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  let R := (exteriorSchur G z).mulVecLin.range
  let F := exteriorVanishingOn G z
  let T := F (W₁ ∪ W₂) × F (W₁ ∪ W₃) × F (W₂ ∪ W₃)
  let g : T →ₗ[K] R :=
    { toFun := fun x => x.1.val + x.2.1.val + x.2.2.val
      map_add' := by
        rintro ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩
        change (x₁.val + y₁.val) + (x₂.val + y₂.val) + (x₃.val + y₃.val) =
          (x₁.val + x₂.val + x₃.val) + (y₁.val + y₂.val + y₃.val)
        abel
      map_smul' := by
        rintro a ⟨x₁, x₂, x₃⟩
        change a • x₁.val + a • x₂.val + a • x₃.val = a • (x₁.val + x₂.val + x₃.val)
        simp only [smul_add] }
  let f := g.codRestrict Z (fun x =>
    Z.add_mem (Z.add_mem (hZ₁ x.1.property) (hZ₂ x.2.1.property)) (hZ₃ x.2.2.property))
  have hInjective : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm ?_ bot_le
    rintro ⟨x₁, x₂, x₃⟩ hx
    rw [Submodule.mem_bot]
    have hEq (u : Outer G z) : x₁.val.val u + x₂.val.val u + x₃.val.val u = 0 :=
      congrArg (fun y : Z => y.val.val u) (LinearMap.mem_ker.mp hx)
    have h₁ := (mem_exteriorVanishingOn G z (W₁ ∪ W₂) _).mp x₁.property
    have h₂ := (mem_exteriorVanishingOn G z (W₁ ∪ W₃) _).mp x₂.property
    have h₃ := (mem_exteriorVanishingOn G z (W₂ ∪ W₃) _).mp x₃.property
    have hz₁ : x₁.val = 0 := by
      apply exteriorVanishingOn_eq_zero_of_three_windows G hG z i j k hij hik hjk
      intro u hu
      change u ∈ (W₁ ∪ W₂) ∪ W₃ at hu
      rcases mem_union.mp hu with h | h
      · exact h₁ _ h
      · have he := hEq u
        rwa [h₂ u (mem_union_right _ h), h₃ u (mem_union_right _ h), add_zero, add_zero] at he
    have hz₂ : x₂.val = 0 := by
      apply exteriorVanishingOn_eq_zero_of_three_windows G hG z i j k hij hik hjk
      intro u hu
      change u ∈ (W₁ ∪ W₂) ∪ W₃ at hu
      rcases mem_union.mp hu with h | h
      · rcases mem_union.mp h with h | h
        · exact h₂ _ (mem_union_left _ h)
        · have he := hEq u
          rwa [h₁ u (mem_union_right _ h), h₃ u (mem_union_left _ h), zero_add, add_zero] at he
      · exact h₂ _ (mem_union_right _ h)
    have hz₃ : x₃.val = 0 := by
      apply exteriorVanishingOn_eq_zero_of_three_windows G hG z i j k hij hik hjk
      intro u hu
      have he := hEq u
      rw [hz₁, hz₂] at he
      simpa using he
    exact Prod.ext (Subtype.ext hz₁) (Prod.ext (Subtype.ext hz₂) (Subtype.ext hz₃))
  have h := LinearMap.finrank_le_finrank_of_injective hInjective
  change finrank K T ≤ finrank K Z at h
  dsimp only [T] at h
  rw [Module.finrank_prod, Module.finrank_prod] at h
  simpa only [Nat.add_assoc, F, W₁, W₂, W₃] using h

/-- The three pairwise losses add within the annihilator of the common columns. -/
theorem two_window_rank_losses_le_common_codimension (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    14 + exteriorSchurRowRank G z S +
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₂)) +
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₃)) +
      finrank K (exteriorVanishingOn G z (W₂ ∪ W₃)) ≤ (seidel G).rank := by
  intro S W₁ W₂ W₃
  let F := exteriorVanishingOn G z
  have hS₁ : S ⊆ W₁ := disjointExterior_mono_omitted G hG z (by simp)
  have hS₂ : S ⊆ W₂ := disjointExterior_mono_omitted G hG z (by simp)
  have h := two_window_rank_losses_le_subspace G hG z i j k hij hik hjk (F S)
    (exteriorVanishingOn_anti G z (hS₁.trans Finset.subset_union_left))
    (exteriorVanishingOn_anti G z (hS₁.trans Finset.subset_union_left))
    (exteriorVanishingOn_anti G z (hS₂.trans Finset.subset_union_left))
  change finrank K (F (W₁ ∪ W₂)) + finrank K (F (W₁ ∪ W₃)) +
    finrank K (F (W₂ ∪ W₃)) ≤ finrank K (F S) at h
  have hs := exteriorSchurRowRank_add_vanishing G z S
  change exteriorSchurRowRank G z S + finrank K (F S) = (exteriorSchur G z).rank at hs
  have ht := exteriorSchur_rank_add G z hG
  change 14 + exteriorSchurRowRank G z S + finrank K (F (W₁ ∪ W₂)) +
    finrank K (F (W₁ ∪ W₃)) + finrank K (F (W₂ ∪ W₃)) ≤ _
  omega

include hG in
/-- Passing from the full columns on a cut to their principal Gram
loses at most twice the dimension of the unseen Schur responses. -/
theorem principal_schur_rank_with_loss (W : Finset (Outer G z)) :
    (seidel G).rank ≤ 14 + (exteriorSchurOn G z W W).rank +
      2 * finrank K (exteriorVanishingOn G z W) := by
  let H := exteriorSchur G z
  let f := (Subtype.val : ↥W → Outer G z)
  have hRows := exteriorSchurRowRank_add_vanishing G z W
  have hCols : (H.submatrix id f).rank = exteriorSchurRowRank G z W := by
    rw [← Matrix.rank_transpose (H.submatrix id f), Matrix.transpose_submatrix,
      exteriorSchur_transpose G z]
  have hLower := symmetric_principal_rank_bound H (exteriorSchur_transpose G z) f
  rw [hCols] at hLower
  change exteriorSchurRowRank G z W + _ = H.rank at hRows
  have hFull : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  change _ ≤ 14 + (H.submatrix f f).rank + _
  omega

include hG in
private theorem principal_rank_eq_full_of_vanishing_rank_zero (W : Finset (Outer G z))
    (hW : finrank K (exteriorVanishingOn G z W) = 0) :
    (exteriorSchurOn G z W W).rank + 14 = (seidel G).rank := by
  let H := exteriorSchur G z
  let f := (Subtype.val : ↥W → Outer G z)
  have hLower := principal_schur_rank_with_loss G hG z W
  rw [hW, mul_zero, add_zero] at hLower
  change _ ≤ 14 + (H.submatrix f f).rank at hLower
  have hUpper := rank_submatrix_le H f f
  have hFull : H.rank + 14 = (seidel G).rank := exteriorSchur_rank_add G z hG
  change (H.submatrix f f).rank + 14 = _
  omega

/-- If the common column span is at most two ranks short of the full
exterior form, at least one pair already retains the full rank. -/
theorem one_pair_full_schur_rank_of_common_columns (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let E (W : Finset (Outer G z)) := exteriorSchurOn G z W W
    (seidel G).rank ≤ 16 + exteriorSchurRowRank G z S →
    (E (W₁ ∪ W₂)).rank + 14 = (seidel G).rank ∨
      (E (W₁ ∪ W₃)).rank + 14 = (seidel G).rank ∨ (E (W₂ ∪ W₃)).rank + 14 = (seidel G).rank := by
  dsimp only
  intro h
  by_contra! hNot
  have h₁ := mt (principal_rank_eq_full_of_vanishing_rank_zero G hG z _) hNot.1
  have h₂ := mt (principal_rank_eq_full_of_vanishing_rank_zero G hG z _) hNot.2.1
  have h₃ := mt (principal_rank_eq_full_of_vanishing_rank_zero G hG z _) hNot.2.2
  have hBudget := two_window_rank_losses_le_common_codimension G hG z i j k hij hik hjk
  dsimp only at hBudget
  omega

/-- If three row sets together detect every Schur image, the two pair
losses sharing the first set fit in its vanishing space. -/
theorem shared_row_set_rank_losses_le (W₁ W₂ W₃ : Finset (Outer G z))
    (hZero : ∀ y : (exteriorSchur G z).mulVecLin.range,
      (∀ u ∈ (W₁ ∪ W₂) ∪ W₃, y.val u = 0) → y = 0) :
    finrank K (exteriorVanishingOn G z (W₁ ∪ W₂)) +
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₃)) ≤ finrank K (exteriorVanishingOn G z W₁) := by
  let A := exteriorVanishingOn G z (W₁ ∪ W₂)
  let B := exteriorVanishingOn G z (W₁ ∪ W₃)
  have hInf : A ⊓ B = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    obtain ⟨ha, hb⟩ := Submodule.mem_inf.mp hy
    apply hZero
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact (mem_exteriorVanishingOn G z (W₁ ∪ W₂) y).mp ha u h
    · exact (mem_exteriorVanishingOn G z (W₁ ∪ W₃) y).mp hb u (mem_union_right _ h)
  have hSup : A ⊔ B ≤ exteriorVanishingOn G z W₁ :=
    sup_le (exteriorVanishingOn_anti G z Finset.subset_union_left)
      (exteriorVanishingOn_anti G z Finset.subset_union_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hInf, finrank_bot, add_zero] at h
  exact h.symm.le.trans (Submodule.finrank_mono hSup)

/-- The three windows from one triangle satisfy the joint loss bound. -/
theorem shared_window_rank_losses_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    finrank K (exteriorVanishingOn G z (W₁ ∪ W₂)) +
      finrank K (exteriorVanishingOn G z (W₁ ∪ W₃)) ≤ finrank K (exteriorVanishingOn G z W₁) := by
  dsimp only
  apply shared_row_set_rank_losses_le G z
  exact exteriorVanishingOn_eq_zero_of_three_windows G hG z i j k hij hik hjk

/-- Three positive pair losses at common codimension three force each
individual window to have codimension two. -/
theorem window_codimension_two_of_three_losses (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let F := exteriorVanishingOn G z
    exteriorSchurRowRank G z S + 3 = (exteriorSchur G z).rank →
    0 < finrank K (F (W₁ ∪ W₂)) →
    0 < finrank K (F (W₁ ∪ W₃)) →
    0 < finrank K (F (W₂ ∪ W₃)) →
    finrank K (F W₁) = 2 := by
  dsimp only
  intro hS h₁₂ h₁₃ h₂₃
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  let F := exteriorVanishingOn G z
  have hS₁ : S ⊆ W₁ := disjointExterior_mono_omitted G hG z (by simp)
  have hS₂ : S ⊆ W₂ := disjointExterior_mono_omitted G hG z (by simp)
  have hDimS := exteriorSchurRowRank_add_vanishing G z S
  change exteriorSchurRowRank G z S + finrank K (F S) = (exteriorSchur G z).rank at hDimS
  change exteriorSchurRowRank G z S + 3 = (exteriorSchur G z).rank at hS
  have hCommon : finrank K (F S) = 3 := by omega
  have hLe : F W₁ ≤ F S := exteriorVanishingOn_anti G z hS₁
  have hLower := shared_window_rank_losses_le G hG z i j k hij hik hjk
  change finrank K (F (W₁ ∪ W₂)) + finrank K (F (W₁ ∪ W₃)) ≤ finrank K (F W₁) at hLower
  change 0 < finrank K (F (W₁ ∪ W₂)) at h₁₂
  change 0 < finrank K (F (W₁ ∪ W₃)) at h₁₃
  change 0 < finrank K (F (W₂ ∪ W₃)) at h₂₃
  have hUpper : finrank K (F W₁) < 3 := by
    by_contra! hThree
    have hEq := Submodule.eq_of_le_of_finrank_le hLe (by omega)
    have hThird : F (W₂ ∪ W₃) = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro y hy
      rw [Submodule.mem_bot]
      have hOn : F (W₂ ∪ W₃) ≤ F W₁ := by
        rw [hEq]
        exact exteriorVanishingOn_anti G z (hS₂.trans Finset.subset_union_left)
      apply exteriorVanishingOn_eq_zero_of_three_windows G hG z i j k hij hik hjk
      intro u hu
      change u ∈ (W₁ ∪ W₂) ∪ W₃ at hu
      rcases mem_union.mp hu with hh | hh
      · rcases mem_union.mp hh with h | h
        · exact (mem_exteriorVanishingOn G z W₁ y).mp (hOn hy) u h
        · exact (mem_exteriorVanishingOn G z (W₂ ∪ W₃) y).mp hy u (mem_union_left _ h)
      · exact (mem_exteriorVanishingOn G z (W₂ ∪ W₃) y).mp hy u (mem_union_right _ hh)
    rw [hThird, finrank_bot] at h₂₃
    exact (Nat.lt_irrefl 0) h₂₃
  change finrank K (F W₁) = 2
  omega

/-- A window whose full column rank is at most one below the exterior
rank belongs to a full-rank pair in every triple containing it. -/
theorem pair_full_schur_rank_of_one_window_columns (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let E (W : Finset (Outer G z)) := exteriorSchurOn G z W W
    (seidel G).rank ≤ 15 + exteriorSchurRowRank G z W₁ →
    (E (W₁ ∪ W₂)).rank + 14 = (seidel G).rank ∨ (E (W₁ ∪ W₃)).rank + 14 = (seidel G).rank := by
  dsimp only
  intro h
  by_contra! hNot
  have h₁ := mt (principal_rank_eq_full_of_vanishing_rank_zero G hG z _) hNot.1
  have h₂ := mt (principal_rank_eq_full_of_vanishing_rank_zero G hG z _) hNot.2
  have hBudget := shared_window_rank_losses_le G hG z i j k hij hik hjk
  dsimp only at hBudget
  have hSingle := exteriorSchurRowRank_add_vanishing G z (disjointExterior G z hG {i, j})
  have hRank := exteriorSchur_rank_add G z hG
  omega

set_option maxHeartbeats 1000000 in
/-- At global rank 36 a rank-30 original window belongs to a
full-rank Schur union for every third group. -/
theorem pair_full_schur_rank_at36_of_window_rank_ge30 (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hRank : (seidel G).rank = 36)
    (hWindow : 30 ≤ (windowMatrix G hG z (univ \ {i, j})).rank) :
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let W₃ := disjointExterior G z hG {j, k}
    let E (W : Finset (Outer G z)) := exteriorSchurOn G z W W
    (E (W₁ ∪ W₂)).rank = 22 ∨ (E (W₁ ∪ W₃)).rank = 22 := by
  dsimp only
  let I := (univ : Finset (Fin 7)) \ {i, j}
  let W := windowExterior G hG z I
  let E := exteriorSchurOn G z W W
  let L := windowLabelEquations G hG z I
  have hFive : I.card = 5 := FloodAsymmetryWindowBalance.card_compl_fanPair hij
  have hSplit := window_rank_add_label_rank_eq G hG z I hFive
  change (windowMatrix G hG z I).rank + _ = 9 + finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range at hSplit
  have hSub : (E.mulVecLin.domRestrict L.mulVecLin.ker).range ≤ E.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_range_self E.mulVecLin x.val
  have hPrincipal : finrank K (E.mulVecLin.domRestrict L.mulVecLin.ker).range ≤ E.rank :=
    Submodule.finrank_mono hSub
  have hRows : E.rank ≤ exteriorSchurRowRank G z W :=
    rank_submatrix_le ((exteriorSchur G z).submatrix (Subtype.val : ↥W → Outer G z) id) id Subtype.val
  change 30 ≤ (windowMatrix G hG z I).rank at hWindow
  have hW : W = disjointExterior G z hG {i, j} := by
    apply congrArg (disjointExterior G z hG)
    ext a
    change a ∈ (univ : Finset (Fin 7)) \ (univ \ {i, j}) ↔ a ∈ ({i, j} : Finset (Fin 7))
    simp
  have hRowMin : 21 ≤ exteriorSchurRowRank G z W := by omega
  rw [hW] at hRowMin
  have hPair := pair_full_schur_rank_of_one_window_columns G hG z i j k hij hik hjk (by
    omega)
  dsimp only at hPair
  rcases hPair with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end

end FloodAsymmetryCommonKernel

end

section

/-!
# Rigidity of the exterior window comparison

The contact matrix of the opposite cut has full column rank. Principal
elimination on the visible union then separates the known entries from
the rank-one ambiguity of the common rank-twenty-one case.
-/

namespace FloodAsymmetryWindowRigidity

open Finset Matrix Module
open FloodGraphFoundation FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift
open FloodAsymmetryExteriorOperator FloodAsymmetryRootCount FloodAsymmetryRootFrame
open FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles FloodAsymmetryOppositeSupport
open FloodAsymmetryThreeWindowGrams FloodAsymmetryCommonKernel
open FloodAsymmetryOppositeGram

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section OppositeCut

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- The opposite vertices as a subset of the full vertex type. -/
def oppositeVertices (I : Finset (Fin 7)) : Finset V :=
  (oppositeRows G hG z I).map (Function.Embedding.subtype (· ∈ exterior G z))

/-- Contacts from the full complement into the opposite cut. -/
def oppositeCutAdjacency (I : Finset (Fin 7)) :
    Matrix (↥((univ : Finset V) \ oppositeVertices G hG z I)) (↥(oppositeRows G hG z I)) K :=
  (G.adjMatrix K).submatrix Subtype.val (fun q => q.val.val)

set_option maxHeartbeats 1100000 in
/-- If the cut contacts vanish, applying the shifted adjacency gives
an eigenvector still confined to the cut. Exact support exclusion forces
both the shifted vector and the initial vector to be zero. -/
theorem oppositeCutAdjacency_ker_eq_bot (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (oppositeCutAdjacency G hG z {i, j, k}).mulVecLin.ker = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let P := oppositeVertices G hG z I
  let u := zeroExtend Q y
  let L := exteriorShift G z
  have hRows (v : V) (hv : v ∉ P) :
      ((G.adjMatrix K) *ᵥ zeroExtend (exterior G z) u) v = 0 := by
    have h := LinearMap.mem_ker.mp hy
    rw [← show ((G.adjMatrix K).submatrix id (Subtype.val : Outer G z → V)) *ᵥ u =
        (G.adjMatrix K) *ᵥ zeroExtend (exterior G z) u from
      (mulVec_zeroExtend _ _ _).symm]
    change ((G.adjMatrix K).submatrix id (Subtype.val : Outer G z → V) *ᵥ zeroExtend Q y) v = 0
    rw [mulVec_zeroExtend, submatrix_submatrix]
    exact congrFun h ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
  have hBalance : fanIncidence G z *ᵥ u = 0 := by
    funext a
    have ha : a.val ∉ P := by
      intro h
      obtain ⟨w, _, hw⟩ := mem_map.mp h
      change w.val = a.val at hw
      have hOutside := ((mem_exterior G).mp w.property).2
      exact hOutside (hw.symm ▸ fan_adj G a)
    have h := hRows a.val ha
    rw [mulVec_zeroExtend] at h
    exact h
  have hOff (w : Outer G z) (hw : w ∉ Q) : (L *ᵥ u) w = 0 := by
    have hNot : w.val ∉ P := by
      intro h
      obtain ⟨v, hv, he⟩ := mem_map.mp h
      exact hw (Subtype.ext he ▸ hv)
    have h := hRows w.val hNot
    rw [mulVec_zeroExtend] at h
    change (((3 : K) • 1 - (G.adjMatrix K).submatrix
      (Subtype.val : Outer G z → V) Subtype.val) *ᵥ u) w = 0
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show u w = 0 from zeroExtend_apply_of_notMem Q y hw]
    change 3 * 0 - ((G.adjMatrix K).submatrix (Subtype.val : Outer G z → V) Subtype.val *ᵥ u) w = 0
    rw [show ((G.adjMatrix K).submatrix (Subtype.val : Outer G z → V) Subtype.val *ᵥ u) w = 0 from h]
    simp
  let ub : balancedExterior G z := ⟨u, LinearMap.mem_ker.mpr hBalance⟩
  have hSquare : L *ᵥ (L *ᵥ u) = 0 :=
    congrArg (fun t : Module.End K (balancedExterior G z) => (t ub).val)
      (balancedShift_mul_self G z hG)
  let t : ↥Q → K := fun q => (L *ᵥ u) q.val
  have hExtend : L *ᵥ u = zeroExtend Q t := by
    funext w
    by_cases hw : w ∈ Q
    · exact (zeroExtend_apply_coe Q t ⟨w, hw⟩).symm
    · rw [zeroExtend_apply_of_notMem Q t hw]
      exact hOff w hw
  have ht : exteriorShift G z *ᵥ zeroExtend Q t = 0 := by rw [← hExtend]; exact hSquare
  have htGlobal := (exterior_eigenvector_iff_zeroExtend G z hG _).mp ht
  have htZero := opposite_eigenvector_eq_zero G hG z i j k hij hik hjk t htGlobal
  have hu : exteriorShift G z *ᵥ u = 0 := by
    rw [hExtend, htZero]
    simp [zeroExtend]
  exact opposite_eigenvector_eq_zero G hG z i j k hij hik hjk y
    ((exterior_eigenvector_iff_zeroExtend G z hG u).mp hu)

theorem oppositeCutAdjacency_rank (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (oppositeCutAdjacency G hG z {i, j, k}).rank = 12 := by
  let C := oppositeCutAdjacency G hG z {i, j, k}
  have h := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hKer : C.mulVecLin.ker = ⊥ := oppositeCutAdjacency_ker_eq_bot G hG z i j k hij hik hjk
  rw [hKer, finrank_bot, add_zero, ← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h.trans (card_three_triangle_opposite G hG z i j k hij hik hjk)

end OppositeCut

section CutGram

variable {F X Q : Type*} [Field F] [Fintype X] [Fintype Q] [DecidableEq Q]

/-- Recover the unique orthogonal change of coordinates of a full
column-rank contact matrix from its row Gram. -/
theorem orthogonal_change_of_cut_contacts (C C' : Matrix X Q F)
    (L : Matrix Q X F) (hLeft : L * C = 1) (hGram : C * Cᵀ = C' * C'ᵀ) :
    ∃ U : Matrix Q Q F, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ C' = C * U := by
  let U := L * C'
  have hRight : Cᵀ * Lᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hLeft
  have hFront : C' * Uᵀ = C := by
    dsimp only [U]
    rw [transpose_mul, ← Matrix.mul_assoc, ← hGram, Matrix.mul_assoc, hRight, Matrix.mul_one]
  have hUU : U * Uᵀ = 1 := by
    change (L * C') * Uᵀ = 1
    rw [Matrix.mul_assoc, hFront, hLeft]
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have hC : C' = C * U := by
    rw [← hFront, Matrix.mul_assoc, hUT, Matrix.mul_one]
  exact ⟨U, hUU, hUT, hC⟩

/-- The off-diagonal quadratic equation recovers the internal block
up to the same orthogonal change. -/
theorem cut_inside_eq_conjugate (M : Matrix X X F) (C C' J : Matrix X Q F)
    (N N' U : Matrix Q Q F) (L : Matrix Q X F)
    (hLeft : L * C = 1) (hU : Uᵀ * U = 1) (hC : C' = C * U)
    (hFix : J * U = J) (hEq : M * C + C * N + C = J)
    (hEq' : M * C' + C' * N' + C' = J) : N' = Uᵀ * N * U := by
  have hRight := congrArg (fun D : Matrix X Q F => D * U) hEq
  simp only [Matrix.add_mul, Matrix.mul_assoc, hFix] at hRight
  have hOther : M * (C * U) + C * (U * N') + C * U = J := by
    simpa only [hC, Matrix.mul_assoc] using hEq'
  have hEqual : C * (N * U) = C * (U * N') :=
    add_left_cancel (add_right_cancel (hRight.trans hOther.symm))
  have hInner := congrArg (fun D : Matrix X Q F => L * D) hEqual
  simp only [← Matrix.mul_assoc, hLeft, Matrix.one_mul] at hInner
  calc
    N' = (Uᵀ * U) * N' := by rw [hU, Matrix.one_mul]
    _ = Uᵀ * (U * N') := Matrix.mul_assoc _ _ _
    _ = Uᵀ * (N * U) := by rw [← hInner]
    _ = Uᵀ * N * U := (Matrix.mul_assoc _ _ _).symm

end CutGram

section PrincipalGluing

variable {O I : Type*} [Fintype O] [Fintype I]

/-- When the two span bounds add to the full rank and the common rank,
the common span is the entire intersection. With at most three extra
directions, at most two cross pairings are needed. -/
theorem full_window_pair_intersection_and_cross_bound {E : Type*}
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    (L U W : Submodule K E) (hU : L ≤ U) (hW : L ≤ W)
    (hFull : U ⊔ W = ⊤)
    (hSum : finrank K U + finrank K W = finrank K E + finrank K L)
    (hSmall : finrank K E ≤ finrank K L + 3) :
    U ⊓ W = L ∧ (finrank K U - finrank K L) * (finrank K W - finrank K L) ≤ 2 := by
  have hDimensions := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hFull, finrank_top, hSum] at hDimensions
  have hIntersection : L = U ⊓ W :=
    Submodule.eq_of_le_of_finrank_le (le_inf hU hW) (by omega)
  refine ⟨hIntersection.symm, ?_⟩
  let a := finrank K U - finrank K L
  let b := finrank K W - finrank K L
  have hU' := Submodule.finrank_mono hU
  have hW' := Submodule.finrank_mono hW
  have hExtras : a + b ≤ 3 := by dsimp [a, b]; omega
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  change a * b ≤ 2
  interval_cases a <;> interval_cases b <;> omega

private theorem eq_zero_of_rank_zero (P : Matrix O O K) (h : P.rank = 0) : P = 0 := by
  have hBot : P.mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have ho : P.col j ∈ P.mulVecLin.range := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [hBot, Submodule.mem_bot] at ho
  exact congrFun ho i

/-- A known principal system of full rank recovers every entry from
the contacts to that system. -/
theorem eq_of_full_rank_principal_contacts (M N : Matrix O O K)
    (hM : Mᵀ = M) (hN : Nᵀ = N) (f : I → O)
    (X : Matrix I O K)
    (hContacts : N.submatrix f id = M.submatrix f id)
    (hSolve : M.submatrix f f * X = M.submatrix f id)
    (hRankM : M.rank ≤ (M.submatrix f f).rank)
    (hRankN : N.rank ≤ (M.submatrix f f).rank) : M = N := by
  have hBlock : N.submatrix f f = M.submatrix f f := by
    ext a b
    exact congrFun (congrFun hContacts a) (f b)
  have hSolveN : N.submatrix f f * X = N.submatrix f id := by
    rw [hBlock, hContacts]
    exact hSolve
  have hm := principal_residual_rank_budget M hM f X hSolve
  have hn := principal_residual_rank_budget N hN f X hSolveN
  rw [hBlock, hContacts] at hn
  have hm0 : (M - Xᵀ * M.submatrix f id).rank = 0 := by omega
  have hn0 : (N - Xᵀ * M.submatrix f id).rank = 0 := by omega
  exact (sub_eq_zero.mp (eq_zero_of_rank_zero _ hm0)).trans
    (sub_eq_zero.mp (eq_zero_of_rank_zero _ hn0)).symm

/-- Each two-by-two minor of a matrix of rank at most one vanishes. -/
theorem entry_product_eq_of_rank_le_one (R : Matrix O O K) (hRank : R.rank ≤ 1)
    (u v p q : O) : R u v * R p q = R u q * R p v := by
  let f : Fin 2 → O := ![u, p]
  let g : Fin 2 → O := ![v, q]
  let C := R.submatrix f g
  have hC : C.rank ≤ 1 := (rank_submatrix_le R f g).trans hRank
  have hDet : C.det = 0 := by
    by_contra h
    have hUnit : IsUnit C := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    rw [rank_of_isUnit C hUnit, Fintype.card_fin] at hC
    omega
  rw [Matrix.det_fin_two] at hDet
  change R u v * R p q - R u q * R p v = 0 at hDet
  exact sub_eq_zero.mp hDet

/-- An all-zero diagonal in a symmetric rank-one block forces those
rows to vanish, even on entries crossing to another window. -/
theorem row_eq_zero_of_rank_le_one_diag_zero (R : Matrix O O K) (hSym : Rᵀ = R)
    (hRank : R.rank ≤ 1) (u : O) (hu : R u u = 0) : ∀ v, R u v = 0 := by
  intro v
  have h := entry_product_eq_of_rank_le_one R hRank u u v v
  have hs : R v u = R u v := congrFun (congrFun hSym u) v
  rw [hu, zero_mul, hs] at h
  exact (mul_eq_zero.mp h.symm).elim id id

/-- A pivot contact in each nonzero principal part determines all the
entries, once the internal entries of the parts are fixed. -/
theorem eq_of_rank_one_pivot_contacts {P : Type*} (R R' : Matrix O O K)
    (hR : Rᵀ = R) (hR' : R'ᵀ = R') (hr : R.rank ≤ 1) (hr' : R'.rank ≤ 1)
    (part : O → P) (hPart : ∀ u v, part u = part v → R u v = R' u v)
    (p : O) (hp : R p p ≠ 0)
    (hContacts : ∀ a : P, (∃ q, part q = a ∧ R q q ≠ 0) →
      ∃ q, part q = a ∧ R q q ≠ 0 ∧ R p q = R' p q) :
    R = R' := by
  have hRow (u : O) : R p u = R' p u := by
    by_cases h : ∃ q, part q = part u ∧ R q q ≠ 0
    · obtain ⟨q, hq, hn, hqContact⟩ := hContacts (part u) h
      apply mul_right_cancel₀ hn
      calc
        _ = R p q * R q u := entry_product_eq_of_rank_le_one R hr p u q q
        _ = R' p q * R' q u := by rw [hqContact, hPart q u hq]
        _ = _ := by rw [← entry_product_eq_of_rank_le_one R' hr' p u q q, ← hPart q q rfl]
    · have hu : R u u = 0 := by
        by_contra! hn
        exact h ⟨u, rfl, hn⟩
      have hpu := row_eq_zero_of_rank_le_one_diag_zero R hR hr u hu p
      have hpu' := row_eq_zero_of_rank_le_one_diag_zero R' hR' hr' u
        ((hPart u u rfl).symm.trans hu) p
      rw [← show R u p = R p u from congrFun (congrFun hR p) u,
        ← show R' u p = R' p u from congrFun (congrFun hR' p) u, hpu, hpu']
  ext u v
  apply mul_right_cancel₀ hp
  calc
    _ = R u p * R p v := entry_product_eq_of_rank_le_one R hr u v p p
    _ = R' u p * R' p v := by
      rw [show R u p = R p u from congrFun (congrFun hR p) u,
        show R' u p = R' p u from congrFun (congrFun hR' p) u, hRow u, hRow v]
    _ = _ := by rw [← entry_product_eq_of_rank_le_one R' hr' u v p p, ← hPart p p rfl]

/-- Symmetric rank-one completions with the principal entries of each
of the three parts prescribed. -/
abbrev ThreePartResiduals (R : Matrix O O K) (part : O → Fin 3) :=
  {T : Matrix O O K // Tᵀ = T ∧ T.rank ≤ 1 ∧
    ∀ u v, part u = part v → T u v = R u v}

private theorem eq_or_eq_neg_of_square_eq (a b : K) (h : a ^ 2 = b ^ 2) :
    a = b ∨ a = -b := by
  have hProd : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hProd with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)

set_option maxHeartbeats 1000000 in
/-- A pivot in one of the three parts leaves at most one sign in
each of the other two parts. -/
theorem card_three_part_residuals_le_four (R : Matrix O O K) (part : O → Fin 3)
    (hR : Rᵀ = R) (hr : R.rank ≤ 1) (p : O) (hp : R p p ≠ 0) :
    Nat.card (ThreePartResiduals R part) ≤ 4 := by
  classical
  let B := (univ : Finset (Fin 3)).erase (part p)
  let hasPivot (a : Fin 3) := ∃ q, part q = a ∧ R q q ≠ 0
  let pivot (a : Fin 3) := if h : hasPivot a then Classical.choose h else p
  have hPivot (a : Fin 3) (h : hasPivot a) :
      part (pivot a) = a ∧ R (pivot a) (pivot a) ≠ 0 := by
    dsimp only [pivot]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let code (T : ThreePartResiduals R part) (a : ↥B) : Bool :=
    decide (T.val p (pivot a.val) = R p (pivot a.val))
  have hSq (T : ThreePartResiduals R part) (q : O) :
      (T.val p q) ^ 2 = (R p q) ^ 2 := by
    have h := entry_product_eq_of_rank_le_one T.val T.property.2.1 p p q q
    have hRef := entry_product_eq_of_rank_le_one R hr p p q q
    have hLocal := T.property.2.2
    rw [hLocal p p rfl, hLocal q q rfl,
      show T.val q p = T.val p q from congrFun (congrFun T.property.1 p) q] at h
    rw [show R q p = R p q from congrFun (congrFun hR p) q] at hRef
    simpa only [pow_two] using h.symm.trans hRef
  have hInj : Function.Injective code := by
    intro T T' he
    have hLocal (u v : O) (h : part u = part v) : T.val u v = T'.val u v :=
      (T.property.2.2 u v h).trans (T'.property.2.2 u v h).symm
    apply Subtype.ext
    apply eq_of_rank_one_pivot_contacts T.val T'.val T.property.1 T'.property.1
      T.property.2.1 T'.property.2.1 part hLocal p
      (fun hz => hp ((T.property.2.2 p p rfl).symm.trans hz))
    intro a ha
    have haR : hasPivot a := by
      obtain ⟨q, hq, hn⟩ := ha
      exact ⟨q, hq, fun hz => hn ((T.property.2.2 q q rfl).trans hz)⟩
    by_cases haP : a = part p
    · exact ⟨p, haP.symm, fun hz => hp ((T.property.2.2 p p rfl).symm.trans hz), hLocal p p rfl⟩
    let q := pivot a
    obtain ⟨hqa, hqn⟩ := hPivot a haR
    refine ⟨q, hqa, fun hz => hqn ((T.property.2.2 q q rfl).symm.trans hz), ?_⟩
    have haB : a ∈ B := mem_erase.mpr ⟨haP, mem_univ _⟩
    have hEq : decide (T.val p q = R p q) = decide (T'.val p q = R p q) :=
      congrFun he ⟨a, haB⟩
    by_cases h : T.val p q = R p q
    · have h' : T'.val p q = R p q := by simpa [h] using hEq.symm
      exact h.trans h'.symm
    · have h' : T'.val p q ≠ R p q := by simpa [h] using hEq.symm
      exact ((eq_or_eq_neg_of_square_eq _ _ (hSq T q)).resolve_left h).trans
        ((eq_or_eq_neg_of_square_eq _ _ (hSq T' q)).resolve_left h').symm
  letI : Fintype (ThreePartResiduals R part) := Fintype.ofFinite _
  have hCount := Fintype.card_le_of_injective code hInj
  rw [Nat.card_eq_fintype_card]
  have hB : Fintype.card (↥B) = 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (mem_univ (part p)), Finset.card_univ, Fintype.card_fin]
  rwa [Fintype.card_fun, Fintype.card_bool, hB] at hCount

/-- The visible matrices with fixed contacts and three fixed
principal restrictions. -/
abbrev VisibleCompletions (M : Matrix O O K) (part : O → Fin 3) (f : I → O) :=
  {T : Matrix O O K // Tᵀ = T ∧ T.rank ≤ 22 ∧
    T.submatrix f id = M.submatrix f id ∧ ∀ u v, part u = part v → T u v = M u v}

set_option maxHeartbeats 1200000 in
/-- A rank-twenty-one common subsystem leaves at most four possible
visible Schur matrices of rank at most twenty-two. -/
theorem card_visible_completions_le_four (M : Matrix O O K)
    (part : O → Fin 3) (f : I → O) (hSym : Mᵀ = M) (hM : M.rank = 22)
    (hRank : (M.submatrix f f).rank = 21) (X : Matrix I O K)
    (hSolve : M.submatrix f f * X = M.submatrix f id) :
    Nat.card (VisibleCompletions M part f) ≤ 4 := by
  classical
  let P := Xᵀ * M.submatrix f id
  let R := M - P
  have hR : Rᵀ = R := principal_residual_symmetric M hSym f X hSolve
  have hRankR : R.rank ≤ 1 := by
    have h := principal_residual_rank_budget M hSym f X hSolve
    change (M.submatrix f f).rank + R.rank ≤ M.rank at h
    omega
  have hNonzero : R ≠ 0 := by
    intro hZero
    have hMP : M = P := sub_eq_zero.mp hZero
    have hLe : P.rank ≤ (M.submatrix f f).rank := by
      change (Xᵀ * M.submatrix f id).rank ≤ _
      rw [← hSolve]
      exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
    rw [← hMP] at hLe
    omega
  obtain ⟨p, hp⟩ : ∃ p, R p p ≠ 0 := by
    by_contra! h
    exact hNonzero (by
      ext i j
      exact row_eq_zero_of_rank_le_one_diag_zero R hR hRankR i (h i) j)
  let reduce (T : VisibleCompletions M part f) : ThreePartResiduals R part := by
    let A := T.val
    have hContacts : A.submatrix f id = M.submatrix f id := T.property.2.2.1
    have hD : A.submatrix f f = M.submatrix f f := by
      ext i j
      exact congrFun (congrFun hContacts i) (f j)
    have hA : A.submatrix f f * X = A.submatrix f id := by
      rw [hContacts, hD]
      exact hSolve
    refine ⟨A - P, ?_, ?_, ?_⟩
    · have h := principal_residual_symmetric A T.property.1 f X hA
      rwa [hContacts] at h
    · have h := principal_residual_rank_budget A T.property.1 f X hA
      rw [hContacts, hD, hRank] at h
      change 21 + (A - P).rank ≤ A.rank at h
      have hUp : A.rank ≤ 22 := T.property.2.1
      omega
    · intro u v h
      change A u v - P u v = M u v - P u v
      exact congrArg (fun x : K => x - P u v) (T.property.2.2.2 u v h)
  have hInjective : Function.Injective reduce := by
    intro A B he
    apply Subtype.ext
    have h : A.val - P = B.val - P := congrArg Subtype.val he
    calc
      A.val = (A.val - P) + P := (sub_add_cancel _ _).symm
      _ = (B.val - P) + P := by rw [h]
      _ = B.val := sub_add_cancel _ _
  exact (Nat.card_le_card_of_injective reduce hInjective).trans
    (card_three_part_residuals_le_four R part hR hRankR p hp)

end PrincipalGluing

end

end FloodAsymmetryWindowRigidity

end

section

/-!
# Joint rank and determinant tests across rooted windows

Responses to different coordinate restrictions of one window are compared
on the same rows. Independent responses to its kernel each require two
additional ranks. At saturation the determinant depends on the paired
radical and the nonsingular part of the window.
-/

namespace FloodAsymmetryWindowComparison

open Matrix Module
open FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator FloodAsymmetryKernelLift
open FloodAsymmetryRootFrame FloodAsymmetryWindowBalance
open FloodAsymmetryCommonKernel FloodAsymmetryOppositeSupport FloodAsymmetryWindowRigidity

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section Responses

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

set_option maxHeartbeats 900000 in
/-- Measure responses to any chosen family in a window kernel, using
only the rows available for every member of the family. -/
theorem window_rank_of_measured_responses {A R : Type*} [Fintype A] [Fintype R]
    (I : Finset (Fin 7)) (hI : I.card = 5)
    (rows : R → Outer G z ⊕ (I × Bool))
    (X : Matrix (↥(windowExterior G hG z I)) A K)
    (hX : windowMatrix G hG z I * X = 0) :
    5 + (windowMatrix G hG z I).rank +
      2 * ((windowExtensionEquations G hG z I).submatrix rows id * X).rank ≤
      (seidel G).rank := by
  let H := windowMatrix G hG z I
  let C := windowExtensionEquations G hG z I
  have hRange : (C * X).mulVecLin.range ≤ (C.mulVecLin.domRestrict H.mulVecLin.ker).range := by
    rintro _ ⟨x, rfl⟩
    have hx : (X *ᵥ x) ∈ H.mulVecLin.ker := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hX, zero_mulVec]
    refine ⟨⟨X *ᵥ x, hx⟩, ?_⟩
    change C *ᵥ (X *ᵥ x) = (C * X) *ᵥ x
    rw [mulVec_mulVec]
  have hDim := Submodule.finrank_mono hRange
  change (C * X).rank ≤ _ at hDim
  have hMeasured : (C.submatrix rows id * X).rank ≤ (C * X).rank := by
    have hProduct : C.submatrix rows id * X = (C * X).submatrix rows id :=
      (Matrix.submatrix_mul C X rows id id Function.bijective_id).symm
    rw [hProduct]
    exact rank_submatrix_le _ _ _
  have hBudget := windowExtension_rank_budget G hG z I hI
  change 5 + H.rank + 2 * (C.submatrix rows id * X).rank ≤ _
  change 5 + H.rank + 2 * finrank K (C.mulVecLin.domRestrict H.mulVecLin.ker).range ≤ _ at hBudget
  omega

private theorem mul_select_columns {S W U : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix S W K) (k : U → W) :
    M * (1 : Matrix W W K).submatrix id k = M.submatrix id k := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl W) k M

set_option maxHeartbeats 900000 in
/-- With two different overlaps, use their own coordinate restrictions
but test their responses together on the intersection of the available
rows. The two families may each have rank one. -/
theorem window_rank_of_two_overlap_responses {A B R S T : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype T]
    {I : Finset (Fin 7)} (hI : I.card = 5)
    (rows : R → Outer G z ⊕ (I × Bool))
    (f : S → windowExterior G hG z I) (g : T → windowExterior G hG z I)
    (X : Matrix S A K) (Y : Matrix T B K)
    (hX : (windowMatrix G hG z I).submatrix id f * X = 0)
    (hY : (windowMatrix G hG z I).submatrix id g * Y = 0) :
    let C := windowExtensionEquations G hG z I
    let R₁ := C.submatrix rows f * X
    let R₂ := C.submatrix rows g * Y
    5 + (windowMatrix G hG z I).rank + 2 * (fromCols R₁ R₂).rank ≤ (seidel G).rank := by
  classical
  dsimp only
  let W := ↥(windowExterior G hG z I)
  let H := windowMatrix G hG z I
  let C := windowExtensionEquations G hG z I
  let E := (1 : Matrix W W K).submatrix id f
  let F := (1 : Matrix W W K).submatrix id g
  have hKernel : H * fromCols (E * X) (F * Y) = 0 := by
    have hE : H * E = H.submatrix id f := mul_select_columns H f
    have hF : H * F = H.submatrix id g := mul_select_columns H g
    rw [mul_fromCols, ← Matrix.mul_assoc H E, ← Matrix.mul_assoc H F, hE, hF,
      show H.submatrix id f * X = 0 from hX, show H.submatrix id g * Y = 0 from hY]
    ext u v
    cases v <;> rfl
  have hMeasured : C.submatrix rows id * fromCols (E * X) (F * Y) =
      fromCols (C.submatrix rows f * X) (C.submatrix rows g * Y) := by
    have hE : C.submatrix rows id * E = C.submatrix rows f :=
      mul_select_columns (C.submatrix rows id) f
    have hF : C.submatrix rows id * F = C.submatrix rows g :=
      mul_select_columns (C.submatrix rows id) g
    rw [mul_fromCols, ← Matrix.mul_assoc (C.submatrix rows id) E,
      ← Matrix.mul_assoc (C.submatrix rows id) F, hE, hF]
  have h := window_rank_of_measured_responses G hG z I hI rows _ hKernel
  rwa [hMeasured] at h

set_option maxHeartbeats 1000000 in
/-- The exterior coverage of one triple suffices to detect the full
response, for vectors on any window whose contacts to those rows are known. -/
theorem window_extension_ker_eq_of_covering_three_windows
    (I : Finset (Fin 7)) (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Finset (Outer G z)) (hCover : visibleExterior G hG z i j k ⊆ T) :
    let C := windowExtensionEquations G hG z I
    let rows := Sum.map (Subtype.val : ↥T → Outer G z) (id : I × Bool → I × Bool)
    (C.submatrix rows id).mulVecLin.ker = C.mulVecLin.ker := by
  intro C rows
  let W := windowExterior G hG z I
  let H := exteriorSchur G z
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change (C.submatrix rows id) *ᵥ x = 0 ↔ C *ᵥ x = 0
  constructor
  · intro hx
    have hRow (r : ↥T ⊕ (I × Bool)) : (C *ᵥ x) (rows r) = 0 := congrFun hx r
    have hExterior : H *ᵥ zeroExtend W x = 0 := by
      apply exteriorSchur_mulVec_eq_zero_of_three_windows G hG z i j k hij hik hjk
      intro u hu
      rw [mulVec_zeroExtend]
      have huT : u ∈ T := hCover (by simpa [visibleExterior, or_assoc] using hu)
      exact hRow (Sum.inl ⟨u, huT⟩)
    rw [mulVec_zeroExtend] at hExterior
    funext r
    cases r with
    | inl u => exact congrFun hExterior u
    | inr a => exact hRow (Sum.inr a)
  · intro hx
    exact funext fun r => congrFun hx (rows r)

/-- At Seidel rank at most thirty-six and window rank at least
twenty-eight, the three pairwise observations must have a consistent
cyclic product even when the three rows are seen in different overlaps. -/
theorem window_response_cycle_at_rank36 (I : Finset (Fin 7)) (hI : I.card = 5)
    (hGlobal : (seidel G).rank ≤ 36) (hLocal : 28 ≤ (windowMatrix G hG z I).rank)
    (X : Matrix (↥(windowExterior G hG z I)) (Fin 3) K)
    (hX : windowMatrix G hG z I * X = 0)
    (a b c : Outer G z ⊕ (I × Bool)) :
    let M := windowExtensionEquations G hG z I * X
    M a 0 * M b 1 * M c 2 = M a 1 * M b 2 * M c 0 := by
  intro M
  let f : Fin 3 → Outer G z ⊕ (I × Bool) := ![a, b, c]
  let N := M.submatrix f (id : Fin 3 → Fin 3)
  have hb := window_rank_of_measured_responses G hG z I hI id X hX
  change 5 + (windowMatrix G hG z I).rank + 2 * M.rank ≤ _ at hb
  have hRank : N.rank ≤ 1 := by
    have h := rank_submatrix_le M f (id : Fin 3 → Fin 3)
    change N.rank ≤ M.rank at h
    omega
  have h₁ := entry_product_eq_of_rank_le_one N hRank 0 0 1 1
  have h₂ := entry_product_eq_of_rank_le_one N hRank 1 0 2 2
  change N 0 0 * N 1 1 * N 2 2 = N 0 1 * N 1 2 * N 2 0
  rw [h₁, mul_assoc, h₂, ← mul_assoc]

end Responses

section Determinants

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

private theorem det_paired_radical (P Z : Matrix J J F) :
    (fromBlocks 0 P Pᵀ Z).det = (-1 : F) ^ Fintype.card J * P.det ^ 2 := by
  let S : Matrix (J ⊕ J) (J ⊕ J) F := fromBlocks 0 1 1 0
  let E : Matrix (J ⊕ J) (J ⊕ J) F := fromBlocks 1 1 0 1
  have hES : E * S = fromBlocks 1 1 1 0 := by
    simp [E, S, fromBlocks_multiply]
  have hE : E.det = 1 := by simp [E]
  have hS := congrArg det hES
  rw [det_mul, hE, one_mul, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul,
    zero_sub, det_neg, det_one, mul_one] at hS
  have hProduct : fromBlocks 0 P Pᵀ Z * S = fromBlocks P 0 Z Pᵀ := by
    simp [S, fromBlocks_multiply]
  have hDet := congrArg det hProduct
  rw [det_mul, hS, det_fromBlocks_zero₁₂, det_transpose, ← pow_two] at hDet
  have hSign : (-1 : F) ^ Fintype.card J * (-1 : F) ^ Fintype.card J = 1 := by
    rw [← mul_pow]
    simp
  calc
    (fromBlocks 0 P Pᵀ Z).det =
        (fromBlocks 0 P Pᵀ Z).det * (-1 : F) ^ Fintype.card J * (-1 : F) ^ Fintype.card J := by
      rw [mul_assoc, hSign, mul_one]
    _ = _ := by rw [hDet, mul_comm]

/-- The determinant of a nonsingular local block and its paired radical
is independent of the unknown Gram among the dual directions. -/
theorem det_of_paired_radical_extension (D : Matrix I I F) (C : Matrix I J F)
    (P Z : Matrix J J F) (hD : IsUnit D) :
    let U := fromCols (0 : Matrix I J F) C
    (fromBlocks D U Uᵀ (fromBlocks 0 P Pᵀ Z)).det =
      D.det * (-1 : F) ^ Fintype.card J * P.det ^ 2 := by
  dsimp only
  letI : Invertible D := D.invertibleOfIsUnitDet ((isUnit_iff_isUnit_det D).mp hD)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc,
    Matrix.mul_fromCols, transpose_fromCols, fromRows_mul_fromCols]
  simp only [Matrix.mul_zero, Matrix.zero_mul, transpose_zero]
  have hBlock : fromBlocks 0 P Pᵀ Z - fromBlocks 0 0 0 (Cᵀ * (D⁻¹ * C)) =
      fromBlocks 0 P Pᵀ (Z - Cᵀ * (D⁻¹ * C)) := by
    ext a b
    cases a <;> cases b <;> simp
  rw [hBlock, det_paired_radical, mul_assoc]

/-- Two nonsingular compressions of full rank have the same determinant
class. The comparison matrix is reconstructed from the common contacts. -/
theorem full_rank_compression_det_mul_square {O : Type*} [Fintype O]
    (M : Matrix O O F) (hM : Mᵀ = M) (X Y : Matrix O I F)
    (hRank : M.rank = Fintype.card I)
    (hX : IsUnit (Xᵀ * (M * X))) (hY : IsUnit (Yᵀ * (M * Y))) :
    ∃ a : F, a ≠ 0 ∧ (Yᵀ * (M * Y)).det = (Xᵀ * (M * X)).det * a ^ 2 := by
  let D := Xᵀ * (M * X)
  let C := Xᵀ * (M * Y)
  let E := Yᵀ * (M * Y)
  let Z := fromCols X Y
  let P := D⁻¹ * C
  have hD : Dᵀ = D := by
    simp only [D, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hC : Cᵀ = Yᵀ * (M * X) := by
    simp only [C, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hGram : Zᵀ * (M * Z) = fromBlocks D C Cᵀ E := by
    rw [show Z = fromCols X Y from rfl, transpose_fromCols, mul_fromCols,
      fromRows_mul_fromCols, hC]
  have hSolve : D * P = C := D.mul_nonsing_inv_cancel_left C ((isUnit_iff_isUnit_det D).mp hX)
  have hl := rank_eliminate_block D C P E hD hSolve
  have hu : (Zᵀ * (M * Z)).rank ≤ M.rank :=
    (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  rw [hGram, hRank] at hu
  rw [rank_of_isUnit D hX] at hl
  have hZeroRank : (E - Cᵀ * P).rank = 0 := by omega
  have hLin : (E - Cᵀ * P).mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hZeroRank)
  have hZero : E - Cᵀ * P = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [mulVecLin_apply, LinearMap.zero_apply, zero_mulVec] using LinearMap.congr_fun hLin x
  have hLeft : Cᵀ = Pᵀ * D := by rw [← hSolve, transpose_mul, hD]
  have hDet : E.det = D.det * P.det ^ 2 := by
    rw [sub_eq_zero.mp hZero, hLeft, det_mul, det_mul, det_transpose]
    ring
  refine ⟨P.det, ?_, hDet⟩
  intro h0
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det E).mp hY))
    (by rw [hDet, h0, zero_pow (by decide : 2 ≠ 0), mul_zero])

end Determinants

end

end FloodAsymmetryWindowComparison

end

section

/-!
# Two exterior neighborhoods with a four-vertex omitted block

The contact lemma treats the coefficients on the omitted block. The
dimension lemma combines two exterior spans with disjoint annihilators.
The graph-to-contact reduction is given in asymmetry/PISTE.md.
-/

namespace FloodAsymmetryExteriorOverlap

open Finset Module
open scoped BigOperators

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section ExteriorRank

open Matrix FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (z : V)

/-- The correction by the all-one matrix preserves the exterior rank. -/
theorem corrected_exterior_rank_eq_seidel (hG : G.IsSRGWith 99 14 1 2) :
    (correctedExterior G z).rank = (seidel G).rank := by
  have hKer : (correctedExterior G z).mulVecLin.ker = (exteriorShift G z).mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hx
      obtain ⟨hb, hs⟩ := (correctedExterior_mulVec_eq_zero_iff G z hG x).mp hx
      simpa only [exteriorSchur_mulVec_of_balanced G z hG x hb] using hs
    · intro hx
      have hb : x ∈ balancedExterior G z :=
        exteriorShift_kernel_le_incidence_kernel G z hG (LinearMap.mem_ker.mpr hx)
      apply (correctedExterior_mulVec_eq_zero_iff G z hG x).mpr
      exact ⟨hb, (exteriorSchur_mulVec_of_balanced G z hG x hb).trans hx⟩
  exact (matrix_rank_eq_of_ker_eq (correctedExterior G z) (exteriorShift G z) hKer).trans
    (exteriorShift_rank_eq_seidel G z hG)

end ExteriorRank

def contactLabels (edge : Fin 4 → Fin 40 → Bool) (w : Fin 40) : Finset (Fin 4) :=
  univ.filter (fun i => edge i w = true)

def contactSites (edge : Fin 4 → Fin 40 → Bool) (i : Fin 4) : Finset (Fin 40) :=
  univ.filter (fun w => edge i w = true)

private theorem mem_contactSites_iff (edge : Fin 4 → Fin 40 → Bool)
    (i : Fin 4) (w : Fin 40) : w ∈ contactSites edge i ↔ i ∈ contactLabels edge w := by
  simp [contactLabels, contactSites]

/-- A constant weighted contact sum fixes every coefficient on the omitted block. -/
theorem opposite_contact_coefficients {F : Type*} [Field F]
    (edge : Fin 4 → Fin 40 → Bool) (x : Fin 4 → F) (a : F)
    (hDegree : ∀ i, 8 ≤ (contactSites edge i).card)
    (hPair : ∀ i j, i ≠ j → ((contactSites edge i) ∩ (contactSites edge j)).card ≤ 2)
    (hMass : (∑ w, (contactLabels edge w).card) ≤ 40)
    (hSum : ∀ w, (∑ i ∈ contactLabels edge w, x i) = a) :
    ∀ i, x i = a := by
  intro i
  by_cases ha : a = 0
  · by_contra hxi
    let C (j : Fin 4) := contactSites edge i ∩ contactSites edge j
    have hCover : contactSites edge i ⊆ (univ.erase i).biUnion C := by
      intro w hw
      by_contra hmiss
      have hs : contactLabels edge w = {i} := by
        ext j
        rw [mem_singleton]
        constructor
        · intro hj
          by_contra hne
          apply hmiss
          exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hne, mem_univ j⟩,
            mem_inter.mpr ⟨hw, (mem_contactSites_iff edge j w).mpr hj⟩⟩
        · intro hji
          subst j
          exact (mem_contactSites_iff edge i w).mp hw
      apply hxi
      simpa only [hs, sum_singleton] using hSum w
    have hSix : 8 ≤ 6 := calc
      8 ≤ (contactSites edge i).card := hDegree i
      _ ≤ ((univ.erase i).biUnion C).card := card_le_card hCover
      _ ≤ ∑ j ∈ univ.erase i, (C j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ (univ.erase i), (2 : ℕ) :=
        sum_le_sum fun j hj => hPair i j (mem_erase.mp hj).1.symm
      _ = 6 := by
        rw [sum_const, card_erase_of_mem (mem_univ i)]
        decide
    omega
  · have hPositive (w : Fin 40) : 1 ≤ (contactLabels edge w).card := by
      by_contra h
      have hEmpty : contactLabels edge w = ∅ := card_eq_zero.mp (by omega)
      have hA := hSum w
      rw [hEmpty, sum_empty] at hA
      exact ha hA.symm
    have hSingleton (w : Fin 40) : (contactLabels edge w).card = 1 := by
      by_contra hw
      have hStrict : 1 < (contactLabels edge w).card := by have := hPositive w; omega
      have hTotal : (∑ _v : Fin 40, (1 : ℕ)) < ∑ v, (contactLabels edge v).card :=
        sum_lt_sum (fun v _ => hPositive v) ⟨w, mem_univ w, hStrict⟩
      rw [show (∑ _v : Fin 40, (1 : ℕ)) = 40 by decide] at hTotal
      omega
    obtain ⟨w, hw⟩ : (contactSites edge i).Nonempty := card_pos.mp (by have := hDegree i; omega)
    obtain ⟨j, hj⟩ := card_eq_one.mp (hSingleton w)
    have hMem := (mem_contactSites_iff edge i w).mp hw
    have heq : i = j := by simpa only [hj, mem_singleton] using hMem
    simpa only [hj, sum_singleton, heq] using hSum w

theorem isotropic_grid_profile_zero (x : ZMod 7)
    (h : (6 * x)^2 + 4 * (4 * x)^2 + 10 * (3 * x)^2 + 4 * x^2 = 0) : x = 0 := by
  have heq : (6 * x)^2 + 4 * (4 * x)^2 + 10 * (3 * x)^2 + 4 * x^2 = 194 * x^2 := by ring
  rw [heq, show (194 : ZMod 7) = 5 by decide] at h
  have hSquare := (mul_eq_zero.mp h).resolve_left (by decide : (5 : ZMod 7) ≠ 0)
  exact (mul_eq_zero.mp (by simpa only [pow_two] using hSquare)).elim id id

/-- Two disjoint annihilators inside the overlap annihilator give a ceiling
bound on the principal ranks of both parents. -/
theorem coupled_exterior_dimensions {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (W U V : Submodule F E)
    (hU : U ≤ W) (hV : V ≤ W) (hDisjoint : Disjoint U V)
    {r c p q h₁ h₂ : ℕ}
    (hr : 2 ≤ r) (hw : finrank F W + c = r)
    (hp : finrank F U + p = r) (hq : finrank F V + q = r)
    (hh₁ : h₁ ≤ r - 2) (hh₂ : h₂ ≤ r - 2)
    (hc₁ : 2 * p ≤ r - 2 + h₁) (hc₂ : 2 * q ≤ r - 2 + h₂) :
    c + 4 + (r - 2 - h₁ + 1) / 2 + (r - 2 - h₂ + 1) / 2 ≤ r := by
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hDisjoint.eq_bot, finrank_bot, Nat.add_zero] at hDim
  have hLe := Submodule.finrank_mono (sup_le hU hV)
  omega

theorem even_rank_overlap_parent_budget {r c h₁ h₂ : ℕ}
    (hEven : r % 2 = 0)
    (hBudget : c + 4 + (r - 2 - h₁ + 1) / 2 + (r - 2 - h₂ + 1) / 2 ≤ r) :
    c + 2 ≤ h₁ / 2 + h₂ / 2 := by
  omega

theorem exterior_parent_ranks_at_thirty_six {c h₁ h₂ : ℕ}
    (hc : 31 ≤ c) (h₁max : h₁ ≤ 34) (h₂max : h₂ ≤ 34)
    (hBudget : c + 4 + (35 - h₁) / 2 + (35 - h₂) / 2 ≤ 36) :
    32 ≤ h₁ ∧ 32 ≤ h₂ ∧ (h₁ = 34 ∨ h₂ = 34) ∧
      (32 ≤ c → h₁ = 34 ∧ h₂ = 34) := by
  omega

/-- The two grid fields have a nonsingular Gram modulo seven. -/
theorem incident_grid_coefficients_zero :
    ∀ a b : ZMod 7, 194 * a + 188 * b = 0 → 188 * a + 194 * b = 0 → a = 0 ∧ b = 0 := by
  decide

section ThreeExteriors

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- A trivial zero-sum relation across three subspaces makes their sum direct. -/
theorem three_annihilators_disjoint (U V Z : Submodule F E)
    (hRelation : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ Z,
      a + b + c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    Disjoint U V ∧ Disjoint (U ⊔ V) Z := by
  constructor
  · refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    have he := hRelation x hx.1 (-x) (V.neg_mem hx.2) 0 Z.zero_mem (by simp)
    rw [he.1]
    exact (⊥ : Submodule F E).zero_mem
  · refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx.1
    have he := hRelation a ha b hb (-x) (Z.neg_mem hx.2) (by rw [hab, add_neg_cancel])
    have hZero : x = 0 := by simpa [he.1, he.2.1] using hab.symm
    rw [hZero]
    exact (⊥ : Submodule F E).zero_mem

/-- Dimension bound on columns common to three exterior neighborhoods. -/
theorem three_exterior_dimensions [FiniteDimensional F E] (W U V Z : Submodule F E)
    (hU : U ≤ W) (hV : V ≤ W) (hZ : Z ≤ W)
    (hUV : Disjoint U V) (hUVZ : Disjoint (U ⊔ V) Z)
    {r c p₁ p₂ p₃ h₁ h₂ h₃ : ℕ}
    (hr : 2 ≤ r) (hw : finrank F W + c = r)
    (hp₁ : finrank F U + p₁ = r) (hp₂ : finrank F V + p₂ = r) (hp₃ : finrank F Z + p₃ = r)
    (hh₁ : h₁ ≤ r - 2) (hh₂ : h₂ ≤ r - 2) (hh₃ : h₃ ≤ r - 2)
    (hc₁ : 2 * p₁ ≤ r - 2 + h₁) (hc₂ : 2 * p₂ ≤ r - 2 + h₂) (hc₃ : 2 * p₃ ≤ r - 2 + h₃) :
    c + 6 + (r - 2 - h₁ + 1) / 2 + (r - 2 - h₂ + 1) / 2 + (r - 2 - h₃ + 1) / 2 ≤ r := by
  have hUVdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hUV.eq_bot, finrank_bot, Nat.add_zero] at hUVdim
  have hUVZdim := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ V) Z
  rw [hUVZ.eq_bot, finrank_bot, Nat.add_zero, hUVdim] at hUVZdim
  have hLe := Submodule.finrank_mono (sup_le (sup_le hU hV) hZ)
  omega

end ThreeExteriors

theorem three_parent_ranks_at_thirty_six {c h₁ h₂ h₃ : ℕ}
    (hBudget : c + 6 + (35 - h₁) / 2 + (35 - h₂) / 2 + (35 - h₃) / 2 ≤ 36) :
    (22 ≤ c → 30 ≤ max h₁ (max h₂ h₃)) ∧
    (c = 24 → h₁ ≤ 30 → h₂ ≤ 30 → h₃ ≤ 30 → h₁ = 30 ∧ h₂ = 30 ∧ h₃ = 30) := by
  omega

theorem thirty_six_saturated_window_columns {d₁ d₂ d₃ columns : ℕ}
    (h₁ : 4 ≤ d₁) (h₂ : 4 ≤ d₂) (h₃ : 4 ≤ d₃)
    (hlower : 24 + d₃ ≤ columns) (hupper : columns + d₁ + d₂ ≤ 36) :
    columns = 28 := by
  omega

section SignedCycle

open Matrix

private def negative_cycle_form : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![1, 1, 0, 0, 0, -1;
     1, 1, 1, 0, 0,  0;
     0, 1, 1, 1, 0,  0;
     0, 0, 1, 1, 1,  0;
     0, 0, 0, 1, 1,  1;
    -1, 0, 0, 0, 1,  1]

private def negative_cycle_inverse : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![0, 4, 3, 0, 4, 3;
     4, 0, 4, 3, 0, 4;
     3, 4, 0, 4, 3, 0;
     0, 3, 4, 0, 4, 3;
     4, 0, 3, 4, 0, 4;
     3, 4, 0, 3, 4, 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- In cyclic order, this matrix is the inverse for one negative edge. -/
theorem negative_cycle_inverse_multiplication :
    negative_cycle_form * negative_cycle_inverse = 1 ∧
      negative_cycle_inverse * negative_cycle_form = 1 := by
  decide

/-- The two outgoing coordinates of any one group lie opposite on the cycle. -/
theorem negative_cycle_opposite_inverse_zero :
    ∀ i : Fin 6, negative_cycle_inverse i i = 0 ∧
      negative_cycle_inverse i (i + 3) = 0 := by
  decide

end SignedCycle

section BlockCompletion

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Homogeneous row and column sums give a checkerboard on a two-by-two block. -/
theorem two_by_two_zero_margins (a b c d : E)
    (hab : a + b = 0) (hac : a + c = 0) (hcd : c + d = 0) :
    b = -a ∧ c = -a ∧ d = a := by
  have hb : b = -a := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hab)
  have hc : c = -a := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hac)
  have hd : d = -c := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hcd)
  exact ⟨hb, hc, by simpa only [hc, neg_neg] using hd⟩

/-- Direction vectors whose four evaluations differ by zero. -/
def constant_four_contacts (p : E →ₗ[F] (Fin 4 → F)) : Submodule F E where
  carrier := {x | ∀ i, p x i = p x 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change p (x + y) i = p (x + y) 0
    simp [hx i, hy i]
  smul_mem' := by
    intro a x hx i
    change p (a • x) i = p (a • x) 0
    simp [hx i]

/-- Injective evaluation at the four omitted marks leaves at most one scalar
after taking differences of evaluations. -/
theorem constant_four_contacts_finrank_le_one
    (p : E →ₗ[F] (Fin 4 → F)) (hp : Function.Injective p) :
    finrank F (constant_four_contacts p) ≤ 1 := by
  let first : constant_four_contacts p →ₗ[F] F :=
    ((LinearMap.proj (0 : Fin 4)).comp p).comp (constant_four_contacts p).subtype
  have hInj : Function.Injective first := by
    intro x y hxy
    change p x.val 0 = p y.val 0 at hxy
    apply Subtype.ext
    apply hp
    funext i
    exact (x.property i).trans (hxy.trans ((y.property i).symm))
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hInj

end BlockCompletion

section PairReconstruction

/-- A private contact avoids every other vertex of the omitted block. -/
theorem private_contact_card_lower_bound {I W : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq W] (sites : I → Finset W) (i : I) (d : ℕ)
    (hDegree : 8 + d ≤ (sites i).card)
    (hPairSum : (∑ j ∈ univ.erase i, (sites i ∩ sites j).card) + d ≤ 4) :
    4 + 2 * d ≤ ((sites i) \ ((univ.erase i).biUnion fun j => sites i ∩ sites j)).card := by
  let used := (univ.erase i).biUnion fun j => sites i ∩ sites j
  have hUsed : used.card + d ≤ 4 :=
    (Nat.add_le_add_right (card_biUnion_le) d).trans hPairSum
  have hCover : sites i ⊆ ((sites i) \ used) ∪ used := by
    intro w hw
    by_cases h : w ∈ used
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h⟩)
  have hCard := (card_le_card hCover).trans (card_union_le _ _)
  change 4 + 2 * d ≤ ((sites i) \ used).card
  omega

variable {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]

private theorem signed_support_card
    (a : I → ℚ) (hSmall : (univ.filter fun i => a i ≠ 0).card ≤ 4) :
    (univ.filter fun i => 0 < a i).card + (univ.filter fun i => a i < 0).card ≤ 4 := by
  let P := univ.filter fun i => 0 < a i
  let N := univ.filter fun i => a i < 0
  have hDisjoint : Disjoint P N := by
    refine Finset.disjoint_left.mpr ?_
    intro i hp hn
    exact (not_lt_of_ge (mem_filter.mp hp).2.le) (mem_filter.mp hn).2
  have hSub : P ∪ N ⊆ univ.filter fun i => a i ≠ 0 := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hi with hi | hi
    · exact (mem_filter.mp hi).2.ne'
    · exact (mem_filter.mp hi).2.ne
  rw [← card_union_of_disjoint hDisjoint]
  exact (card_le_card hSub).trans hSmall

private theorem signed_contact_minority_false
    (left right : I → Finset W)
    (hDegree : ∀ i, 6 ≤ (left i).card)
    (hSame : ∀ i j, i ≠ j → (left i ∩ left j).card ≤ 1)
    (hMate : ∀ i, (left i ∩ right i).card ≤ 1)
    (hCross : ∀ i j, i ≠ j → (left i ∩ right j).card ≤ 2)
    (a : I → ℚ) (hsome : ∃ i, 0 < a i)
    (hSmall : (univ.filter fun i => a i ≠ 0).card ≤ 4)
    (hMinority : (univ.filter fun i => 0 < a i).card ≤ 2)
    (hEqual : ∀ w, (∑ i, if w ∈ left i then a i else 0) =
      ∑ i, if w ∈ right i then a i else 0) : False := by
  obtain ⟨u, hu⟩ := hsome
  let P := univ.filter fun i => 0 < a i
  let N := univ.filter fun i => a i < 0
  have huP : u ∈ P := mem_filter.mpr ⟨mem_univ _, hu⟩
  let L := N.biUnion fun i => left u ∩ left i
  let M := left u ∩ right u
  let R := (P.erase u).biUnion fun i => left u ∩ right i
  have hCover : left u ⊆ (L ∪ M) ∪ R := by
    intro w hw
    by_contra hm
    have hL : w ∉ L := fun h => hm (mem_union_left _ (mem_union_left _ h))
    have hM : w ∉ M := fun h => hm (mem_union_left _ (mem_union_right _ h))
    have hR : w ∉ R := fun h => hm (mem_union_right _ h)
    have hl (i : I) (_ : i ∈ univ) : 0 ≤ (if w ∈ left i then a i else 0) := by
      split_ifs with hi
      · by_contra! hn
        exact hL (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩,
          mem_inter.mpr ⟨hw, hi⟩⟩)
      · exact le_rfl
    have hr (i : I) (_ : i ∈ univ) : (if w ∈ right i then a i else 0) ≤ 0 := by
      split_ifs with hi
      · by_contra! hp
        by_cases h : i = u
        · subst i
          exact hM (mem_inter.mpr ⟨hw, hi⟩)
        · exact hR (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hp⟩⟩,
            mem_inter.mpr ⟨hw, hi⟩⟩)
      · exact le_rfl
    have hlSum : 0 < ∑ i, if w ∈ left i then a i else 0 := calc
      _ < (if w ∈ left u then a u else 0) := by simpa only [if_pos hw] using hu
      _ ≤ _ := single_le_sum hl (mem_univ u)
    rw [hEqual w] at hlSum
    exact (not_lt_of_ge (sum_nonpos hr)) hlSum
  have hLeft : L.card ≤ N.card := calc
    _ ≤ ∑ i ∈ N, (left u ∩ left i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ N, (1 : ℕ) := sum_le_sum fun i hi => hSame u i fun h => by
      subst i
      exact (not_lt_of_ge hu.le) (mem_filter.mp hi).2
    _ = _ := by simp
  have hRight : R.card ≤ 2 * (P.card - 1) := calc
    _ ≤ ∑ i ∈ P.erase u, (left u ∩ right i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ P.erase u, (2 : ℕ) := sum_le_sum fun i hi =>
      hCross u i (mem_erase.mp hi).1.symm
    _ = _ := by simp [card_erase_of_mem huP, Nat.mul_comm]
  have hTop := (card_le_card hCover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hMid : M.card ≤ 1 := hMate u
  have hSet : P.card + N.card ≤ 4 := signed_support_card a hSmall
  have hNonempty : 0 < P.card := card_pos.mpr ⟨u, huP⟩
  have hLe : P.card ≤ 2 := hMinority
  have hSix := hDegree u
  omega

/-- The common-window differences on at most four pairs, together with the
sum of their coefficients, determine those coefficients over the rationals. -/
theorem small_sumzero_contact_kernel_zero
    (left right : I → Finset W)
    (hDegree : ∀ i, 6 ≤ (left i).card)
    (hSame : ∀ i j, i ≠ j → (left i ∩ left j).card ≤ 1)
    (hMate : ∀ i, (left i ∩ right i).card ≤ 1)
    (hCross : ∀ i j, i ≠ j → (left i ∩ right j).card ≤ 2)
    (a : I → ℚ) (hSum : ∑ i, a i = 0)
    (hSmall : (univ.filter fun i => a i ≠ 0).card ≤ 4)
    (hEqual : ∀ w, (∑ i, if w ∈ left i then a i else 0) =
      ∑ i, if w ∈ right i then a i else 0) : a = 0 := by
  by_contra hz
  obtain ⟨u, hu⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hall
    exact hz (funext hall)
  have hPositive : ∃ i, 0 < a i := by
    by_contra! h
    have hlt : a u < 0 := lt_of_le_of_ne (h u) hu
    have ht : (∑ i, a i) < ∑ _i : I, (0 : ℚ) :=
      sum_lt_sum (fun i _ => h i) ⟨u, mem_univ _, hlt⟩
    simp [hSum] at ht
  have hNegative : ∃ i, a i < 0 := by
    by_contra! h
    have hlt : 0 < a u := lt_of_le_of_ne (h u) hu.symm
    have ht : (∑ _i : I, (0 : ℚ)) < ∑ i, a i :=
      sum_lt_sum (fun i _ => h i) ⟨u, mem_univ _, hlt⟩
    simp [hSum] at ht
  by_cases hp : (univ.filter fun i => 0 < a i).card ≤ 2
  · exact signed_contact_minority_false left right hDegree hSame hMate hCross a
      hPositive hSmall hp hEqual
  · have hn : (univ.filter fun i => a i < 0).card ≤ 2 := by
      have h := signed_support_card a hSmall
      omega
    have hEqualNeg (w : W) :
        (∑ i, if w ∈ left i then -a i else 0) = ∑ i, if w ∈ right i then -a i else 0 := by
      have hPull (S : I → Finset W) :
          (∑ i, if w ∈ S i then -a i else 0) = -(∑ i, if w ∈ S i then a i else 0) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl (fun i _ => by split_ifs <;> simp)
      rw [hPull, hPull, hEqual w]
    apply signed_contact_minority_false left right hDegree hSame hMate hCross (fun i => -a i)
    · simpa only [Left.neg_pos_iff] using hNegative
    · simpa only [neg_ne_zero] using hSmall
    · simpa only [Left.neg_pos_iff] using hn
    · exact hEqualNeg

end PairReconstruction

section SaturatedConstants

open Matrix

private def label_sum_form : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  !![2, 5, 5; 5, 2, 5; 5, 5, 2]

set_option maxRecDepth 8192 in
/-- The pure-label projection of the constant evaluation onto the three sums. -/
theorem label_sum_constant_projection :
    label_sum_form *ᵥ ![-1, -1, -1] = ![2, 2, 2] ∧
      dotProduct (![2, 2, 2] : Fin 3 → ZMod 7) ![-1, -1, -1] = 1 := by
  decide

set_option maxRecDepth 8192 in
/-- In opposite-group order the projected indicators have diagonal six
and pairings two. -/
theorem label_sum_opposite_projection :
    let contacts : Matrix (Fin 3) (Fin 3) (ZMod 7) := !![0, 4, 4; 4, 0, 4; 4, 4, 0]
    let projected : Matrix (Fin 3) (Fin 3) (ZMod 7) := !![-2, -1, -1; -1, -2, -1; -1, -1, -2]
    label_sum_form * projected = contacts ∧
      contactsᵀ * projected = !![6, 2, 2; 2, 6, 2; 2, 2, 6] := by
  decide

/-- If the constant is represented by coefficients of sum minus one, adding
the all-one matrix to the symmetric form removes exactly one rank. -/
theorem rank_add_all_ones_drop_one {F I : Type*} [Field F] [Fintype I] [Nonempty I]
    (M : Matrix I I F) (hM : Mᵀ = M) (x : I → F)
    (hx : M *ᵥ x = 1) (hsum : ∑ i, x i = -1) :
    (M + of (fun _ _ => (1 : F))).rank + 1 = M.rank := by
  classical
  let J : Matrix I I F := of (fun _ _ => 1)
  let T := M + J
  let U := T.mulVecLin.range
  let L := F ∙ (1 : I → F)
  have hJ (v : I → F) : J *ᵥ v = (∑ i, v i) • (1 : I → F) := by
    ext i
    simp [J, mulVec, dotProduct]
  have hShift (v : I → F) : T *ᵥ v = M *ᵥ v + (∑ i, v i) • (1 : I → F) := by
    change (M + J) *ᵥ v = _
    rw [add_mulVec, hJ]
  have hTx : T *ᵥ x = 0 := by rw [hShift, hx, hsum, neg_one_smul, add_neg_cancel]
  have hT : Tᵀ = T := by
    have hJt : Jᵀ = J := by ext i j; rfl
    change (M + J)ᵀ = M + J
    rw [transpose_add, hM, hJt]
  have hOnes : (1 : I → F) ≠ 0 := fun h => one_ne_zero
    (congrFun h (Classical.choice inferInstance))
  have hRange : U ⊔ L = M.mulVecLin.range := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨v, rfl⟩
        refine ⟨v + (∑ i, v i) • x, ?_⟩
        rw [map_add, map_smul, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, hx, hShift]
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x, hx⟩
    · rintro _ ⟨v, rfl⟩
      refine Submodule.mem_sup.mpr ⟨T *ᵥ v, ⟨v, rfl⟩, (-(∑ i, v i)) • 1,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
      rw [mulVecLin_apply, hShift, neg_smul, add_neg_cancel_right]
  have hDisjoint : Disjoint U L := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v, rfl⟩ hL
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hL
    change c • (1 : I → F) = T *ᵥ v at hc
    have hDot : dotProduct x (T *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, hTx, zero_dotProduct]
    have hSum : dotProduct x (1 : I → F) = -1 := by simpa [dotProduct] using hsum
    have hZero := congrArg (dotProduct x) hc
    rw [dotProduct_smul, smul_eq_mul, hSum, hDot, mul_neg_one, neg_eq_zero] at hZero
    change T *ᵥ v = 0
    rw [← hc, hZero, zero_smul]
  change finrank F U + 1 = finrank F M.mulVecLin.range
  have h := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [hRange, hDisjoint.eq_bot, finrank_bot, add_zero, finrank_span_singleton hOnes] at h
  exact h.symm

end SaturatedConstants

section IntegralOverlapFields

open Matrix FloodGraphFoundation

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable local instance overlapAdjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V)

/-- The integer marking projection on a coefficient vector of sum zero. -/
noncomputable def balancedOverlapField (w : V → ℤ) : V → ℤ :=
  (3 : ℤ) • w - G.adjMatrix ℤ *ᵥ w

theorem balancedOverlapField_eigen (hG : G.IsSRGWith 99 14 1 2)
    (w : V → ℤ) (hSum : ∑ v, w v = 0) :
    G.adjMatrix ℤ *ᵥ balancedOverlapField G w = (-4 : ℤ) • balancedOverlapField G w := by
  let A := G.adjMatrix ℤ
  let J : Matrix V V ℤ := of (fun _ _ => 1)
  have hA : A * A + A = (12 : ℤ) • 1 + (2 : ℤ) • J := adjacency_equation G ℤ hG
  have hJ : J *ᵥ w = 0 := by
    funext v
    simp [J, mulVec, dotProduct, hSum]
  have hAA : A *ᵥ (A *ᵥ w) + A *ᵥ w = (12 : ℤ) • w := by
    rw [mulVec_mulVec, ← add_mulVec, hA, add_mulVec, smul_mulVec, one_mulVec,
      smul_mulVec, hJ, smul_zero, add_zero]
  change A *ᵥ ((3 : ℤ) • w - A *ᵥ w) = (-4 : ℤ) • ((3 : ℤ) • w - A *ᵥ w)
  rw [mulVec_sub, mulVec_smul, eq_sub_of_add_eq hAA]
  module

/-- The pairing of two projected coefficient vectors is seven times the
pairing with only the second vector projected. -/
theorem balancedOverlapField_pairing (hG : G.IsSRGWith 99 14 1 2)
    (w u : V → ℤ) (hSum : ∑ v, u v = 0) :
    balancedOverlapField G w ⬝ᵥ balancedOverlapField G u =
      7 * (w ⬝ᵥ balancedOverlapField G u) := by
  let y := balancedOverlapField G u
  have he : G.adjMatrix ℤ *ᵥ y = (-4 : ℤ) • y := balancedOverlapField_eigen G hG u hSum
  rw [dotProduct_comm (balancedOverlapField G w) (balancedOverlapField G u)]
  change y ⬝ᵥ ((3 : ℤ) • w - G.adjMatrix ℤ *ᵥ w) = 7 * (w ⬝ᵥ y)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose,
    G.transpose_adjMatrix, he, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm y w]
  ring

theorem balancedOverlapField_norm (hG : G.IsSRGWith 99 14 1 2)
    (w : V → ℤ) (hSum : ∑ v, w v = 0) :
    (∑ v, balancedOverlapField G w v ^ 2) =
      7 * (3 * (w ⬝ᵥ w) - w ⬝ᵥ (G.adjMatrix ℤ *ᵥ w)) := by
  rw [show (∑ v, balancedOverlapField G w v ^ 2) =
      balancedOverlapField G w ⬝ᵥ balancedOverlapField G w by simp [dotProduct, pow_two],
    balancedOverlapField_pairing G hG w w hSum]
  change 7 * (w ⬝ᵥ ((3 : ℤ) • w - G.adjMatrix ℤ *ᵥ w)) = _
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]

end IntegralOverlapFields

section MixedBlockGram

open Matrix FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryKernelLift

noncomputable local instance mixedAdjacencyDecidable {V : Type*} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

/-- Adjoining block indicators to exterior coordinates is a compression
of the same Schur form, even when the two families are dependent. -/
theorem mixed_block_gram_rank_le {F O R B : Type*} [Field F] [Fintype O] [Fintype R] [Fintype B]
    (M : Matrix O O F) (hM : Mᵀ = M) (X : Matrix O R F) (U : Matrix O B F) :
    let C := Xᵀ * (M * U)
    (fromBlocks (Xᵀ * (M * X)) C Cᵀ (Uᵀ * (M * U))).rank ≤ M.rank := by
  dsimp only
  have hCross : (Xᵀ * (M * U))ᵀ = Uᵀ * (M * X) := by
    simp only [transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hGram : (fromCols X U)ᵀ * (M * fromCols X U) =
      fromBlocks (Xᵀ * (M * X)) (Xᵀ * (M * U)) ((Xᵀ * (M * U))ᵀ) (Uᵀ * (M * U)) := by
    rw [transpose_fromCols, mul_fromCols, fromRows_mul_fromCols, hCross]
  rw [← hGram]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

/-- The mixed Gram spends only the ranks remaining after the fourteen
fan coordinates have been eliminated. -/
theorem mixed_block_gram_seidel_budget {V R B : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype B] (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) (z : V)
    (X : Matrix (Outer G z) R K) (U : Matrix (Outer G z) B K) :
    let M := exteriorSchur G z
    let C := Xᵀ * (M * U)
    14 + (fromBlocks (Xᵀ * (M * X)) C Cᵀ (Uᵀ * (M * U))).rank ≤ (seidel G).rank := by
  dsimp only
  have hRank := mixed_block_gram_rank_le (exteriorSchur G z) (exteriorSchur_transpose G z) X U
  have hSplit := exteriorSchur_rank_add G z hG
  dsimp only at hRank
  omega

/-- Nonzero exterior responses to the kernel of the mixed Gram spend two
more ranks each, as long as the responses are independent. -/
theorem mixed_block_gram_kernel_budget {V R B : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype B] (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) (z : V)
    (X : Matrix (Outer G z) R K) (U : Matrix (Outer G z) B K) :
    let M := exteriorSchur G z
    let Y := fromCols X U
    let Q := Yᵀ * (M * Y)
    14 + Q.rank + 2 * finrank K ((M * Y).mulVecLin.domRestrict Q.mulVecLin.ker).range ≤
      (seidel G).rank := by
  dsimp only
  have hRank := symmetric_compression_rank_with_kernel_failures
    (exteriorSchur G z) (exteriorSchur_transpose G z) (fromCols X U)
  have hSplit := exteriorSchur_rank_add G z hG
  dsimp only at hRank
  omega

/-- Once the known terms are removed from three row sums, their
remaining symmetric pairings are uniquely determined over the integers. -/
theorem three_pairings_from_row_sums {x y z a b c : ℤ}
    (ha : x + y = a) (hb : x + z = b) (hc : y + z = c) :
    2 * x = a + b - c ∧ 2 * y = a + c - b ∧ 2 * z = b + c - a := by
  omega

/-- Isotropy of the full responses gives a Gram identity on the
measured exterior and the differences of the omitted fibres. -/
theorem paired_fibre_gram_identity {F X L W : Type*} [Field F] [Fintype X]
    [Fintype L] [Fintype W] [DecidableEq X]
    (B : Matrix L X F) (C : Matrix X W F) (U V : Matrix L W F)
    (hSum : U + V = -(B * C)) (hIso : Cᵀ * C + Uᵀ * U + Vᵀ * V = 0) :
    Cᵀ * ((1 + 1 + Bᵀ * B) * C) + (U - V)ᵀ * (U - V) = 0 := by
  have hSumGram := congrArg (fun P : Matrix L W F => Pᵀ * P) hSum
  simp only [transpose_neg, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc] at hSumGram
  have hExpand :
      Cᵀ * C + Cᵀ * C + (U + V)ᵀ * (U + V) + (U - V)ᵀ * (U - V) =
        (Cᵀ * C + Uᵀ * U + Vᵀ * V) + (Cᵀ * C + Uᵀ * U + Vᵀ * V) := by
    simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hSumGram, hIso, zero_add] at hExpand
  simpa only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc] using hExpand

/-- A Gram obtained after eliminating unmeasured contrasts fits in the
sum of the fibre-difference space and the contrast space. -/
theorem projected_fibre_rank_with_responses {F L B W : Type*} [Field F] [Fintype L]
    [Fintype B] [Fintype W] (D : Matrix L L F) (T : Matrix B B F)
    (hD : Dᵀ = D) (hT : Tᵀ = T) (R : Matrix L W F) (Z : Matrix B W F)
    (G : Matrix W W F) (hG : G = -(Rᵀ * (D * R)) - Zᵀ * (T * Z)) :
    let A : Matrix (L ⊕ B) (L ⊕ B) F := fromBlocks (-D) 0 0 (-T)
    let J := A * fromRows R Z
    G.rank + 2 * finrank F (J.mulVecLin.domRestrict G.mulVecLin.ker).range ≤
      Fintype.card L + Fintype.card B := by
  dsimp only
  let A : Matrix (L ⊕ B) (L ⊕ B) F := fromBlocks (-D) 0 0 (-T)
  let J := fromRows R Z
  have hA : Aᵀ = A := by simp [A, fromBlocks_transpose, hD, hT]
  have hContacts : A * J = fromRows (-(D * R)) (-(T * Z)) := by
    simp [A, J, fromBlocks_mul_fromRows]
  have hGram : Jᵀ * (A * J) = G := by
    rw [hContacts, hG]
    simp [J, transpose_fromRows, fromCols_mul_fromRows, sub_eq_add_neg]
  have hRank := symmetric_compression_rank_with_kernel_failures A hA J
  dsimp only at hRank
  rw [hGram] at hRank
  exact hRank.trans (by simpa only [Fintype.card_sum] using Matrix.rank_le_card_width A)

/-- Invisible responses of the full system are still counted when only a
subfamily of its Gram is read. -/
theorem projected_rank_with_invisible_subspace {F L S W : Type*} [Field F] [Fintype L]
    [Fintype S] [Fintype W] (A : Matrix L L F) (hA : Aᵀ = A)
    (X : Matrix L S F) (Y : Matrix S W F) (N : Submodule F (S → F))
    (hRad : N ≤ (Xᵀ * (A * X)).mulVecLin.ker)
    (hInj : Function.Injective ((A * X).mulVecLin.domRestrict N)) :
    (Yᵀ * ((Xᵀ * (A * X)) * Y)).rank + 2 * finrank F N ≤ Fintype.card L := by
  let H := Xᵀ * (A * X)
  let C := (A * X).mulVecLin
  have hImage : (C.domRestrict N).range ≤ (C.domRestrict H.mulVecLin.ker).range := by
    intro y hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    exact LinearMap.mem_range.mpr ⟨⟨x.val, hRad x.property⟩, hx⟩
  have hDim := Submodule.finrank_mono hImage
  rw [LinearMap.finrank_range_of_inj hInj] at hDim
  have hRank := symmetric_compression_rank_with_kernel_failures A hA X
  dsimp only at hRank
  change H.rank + 2 * finrank F (C.domRestrict H.mulVecLin.ker).range ≤ A.rank at hRank
  have hObserved : (Yᵀ * (H * Y)).rank ≤ H.rank :=
    (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  have hAmbient := Matrix.rank_le_card_width A
  change (Yᵀ * (H * Y)).rank + 2 * finrank F N ≤ Fintype.card L
  omega

/-- The codimension budget gives an upper bound on the original rank. -/
theorem observed_fibre_rank_upper (m h g b : ℕ) (hm : h ≤ m)
    (hBudget : g + 2 * ((m - h + 1) / 2) ≤ b) :
    m ≤ h + 2 * ((b - g) / 2) := by
  omega

end MixedBlockGram

section OppositeContactRecovery

open Matrix

/-- Coordinates divisible by the same integer give Gram entries divisible
by its square, using the actual integer lifts. -/
theorem opposite_dot_dvd_square {I : Type*} [Fintype I]
    (p : ℤ) (u v : I → ℤ) (hu : ∀ i, p ∣ u i) (hv : ∀ i, p ∣ v i) :
    p * p ∣ u ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.dvd_sum (fun i _ => mul_dvd_mul (hu i) (hv i))

/-- Retain a proposed binary contact only when its error fits in the
two remaining rational squared norms. -/
theorem opposite_projection_band {I : Type*} [Fintype I] (u v : I → ℚ)
    (target numerator radius variance : ℚ)
    (hError : target - numerator = 16 * (u ⬝ᵥ v))
    (hRadius : radius = 16 * (u ⬝ᵥ u))
    (hVariance : variance = 16 * (v ⬝ᵥ v)) :
    (target - numerator)^2 ≤ radius * variance := by
  have hCS : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, pow_two] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
  rw [hError, hRadius, hVariance, mul_pow]
  calc
    _ ≤ (16 : ℚ)^2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = _ := by ring

/-- With one hyperbolic half fixed, the products depend linearly on
the coordinates in the other half. -/
theorem hyperbolic_contacts_linear {F I U : Type*} [Field F] [Fintype I] [Fintype U]
    [DecidableEq U] (B Z : Matrix I U F) :
    let J : Matrix (U ⊕ U) (U ⊕ U) F := fromBlocks 0 1 1 0
    let W := fromRows Bᵀ Zᵀ
    Wᵀ * (J * W) = B * Zᵀ + Z * Bᵀ := by
  dsimp only
  rw [fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp

/-- A shear keeps the hyperbolic contacts fixed while normalizing one
coordinate on the residual line. -/
theorem hyperbolic_line_gauge {F : Type*} [Field F] (hTwo : (2 : F) ≠ 0)
    (b c z w Z W d t : F) :
    b * (Z - d * t * W - d * t^2 * c / 2) +
        c * (z - d * t * w - d * t^2 * b / 2) +
        d * (w + t * b) * (W + t * c) =
      b * Z + c * z + d * w * W := by
  field_simp
  ring

/-- A common-column remainder with two missing dimensions and a one-dimensional
radical has the hyperbolic plane and exactly one further coordinate. -/
theorem rank_twenty_residual_dimensions (m c h : ℕ) (hC : c = m - 2)
    (hHC : h ≤ c) (hBudget : 2 * c ≤ m + h) (hm : 4 ≤ m) :
    (m - h = 2 ∧ c - h = 0) ∨ (m - h = 3 ∧ c - h = 1) ∨
      (m - h = 4 ∧ c - h = 2) := by
  omega

/-- A row of nonnegative integers is determined by its least nonnegative
residues when its full sum is already the sum of those residues. -/
theorem residual_row_eq_of_mod_seven_and_sum {I : Type*} [Fintype I]
    (a b : I → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i ∧ b i < 7)
    (hResidue : ∀ i, a i % 7 = b i) (hSum : (∑ i, a i) = ∑ i, b i) :
    a = b := by
  have hLe (i : I) : b i ≤ a i := by
    have hA := ha i
    have hB := hb i
    have hR := hResidue i
    omega
  funext i
  exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := b) (g := a)
    (fun j _ => hLe j)).mp hSum.symm i (Finset.mem_univ i)).symm

end OppositeContactRecovery

end FloodAsymmetryExteriorOverlap

end

section

/-!
# A common kernel for several window response bounds

The window rank bounds constrain intersections with one remaining
Schur kernel. These inequalities compare the demands on that kernel.
-/

namespace FloodAsymmetryWindowKernelGluing

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two demands on one kernel force a lower bound on their common part. -/
theorem two_intersection_bound (R S T : Submodule K V) :
    finrank K (R ⊓ S : Submodule K V) + finrank K (R ⊓ T : Submodule K V) ≤
      finrank K R + finrank K (R ⊓ (S ⊓ T) : Submodule K V) := by
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ S) (R ⊓ T)
  have hSup : (R ⊓ S) ⊔ (R ⊓ T) ≤ R := sup_le inf_le_left inf_le_left
  have hInf : (R ⊓ S) ⊓ (R ⊓ T) = R ⊓ (S ⊓ T) := by
    simp [inf_left_comm, inf_comm]
  rw [hInf] at hDim
  have hRank := Submodule.finrank_mono hSup
  omega

/-- Three window demands can force a common null direction. -/
theorem three_intersection_bound (R S T U : Submodule K V) :
    finrank K (R ⊓ S : Submodule K V) + finrank K (R ⊓ T : Submodule K V) +
      finrank K (R ⊓ U : Submodule K V) ≤
      2 * finrank K R + finrank K (R ⊓ ((S ⊓ T) ⊓ U) : Submodule K V) := by
  have hST := two_intersection_bound R S T
  have hSTU := two_intersection_bound R (S ⊓ T) U
  omega

private theorem sup_deficit_le {A B S T : Submodule K V} (hA : A ≤ S) (hB : B ≤ T) :
    finrank K A + finrank K B + finrank K (S ⊔ T : Submodule K V) ≤
      finrank K (A ⊔ B : Submodule K V) + finrank K S + finrank K T := by
  have hAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hST := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hInf := Submodule.finrank_mono (inf_le_inf hA hB)
  omega

/-- Dependencies among the three domains bound how much of their demands can coincide. -/
theorem three_span_bound (R S T U : Submodule K V) :
    finrank K (R ⊓ S : Submodule K V) + finrank K (R ⊓ T : Submodule K V) +
      finrank K (R ⊓ U : Submodule K V) + finrank K ((S ⊔ T) ⊔ U : Submodule K V) ≤
      finrank K R + finrank K S + finrank K T + finrank K U := by
  have hS : R ⊓ S ≤ S := inf_le_right
  have hT : R ⊓ T ≤ T := inf_le_right
  have hU : R ⊓ U ≤ U := inf_le_right
  have hST := sup_deficit_le hS hT
  have hSTU := sup_deficit_le (sup_le_sup hS hT) hU
  have hInR : ((R ⊓ S) ⊔ (R ⊓ T)) ⊔ (R ⊓ U) ≤ R :=
    sup_le (sup_le inf_le_left inf_le_left) inf_le_left
  have hRank := Submodule.finrank_mono hInR
  omega

/-- When the demand reaches the dimension of the domain, the whole domain is in the kernel. -/
theorem le_kernel_of_saturated_intersection (R S : Submodule K V)
    (h : finrank K S ≤ finrank K (R ⊓ S : Submodule K V)) : S ≤ R := by
  have hEq : R ⊓ S = S := Submodule.eq_of_le_of_finrank_le inf_le_right h
  exact hEq ▸ inf_le_left

/-- A measured restriction that exhausts the full rank has the same kernel. -/
theorem response_kernel_of_saturated_rank {W Z : Type*}
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (f : V →ₗ[K] W) (m : W →ₗ[K] Z)
    (h : finrank K f.range ≤ finrank K (m.comp f).range) : (m.comp f).ker = f.ker := by
  have hLe : f.ker ≤ (m.comp f).ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simp [hx]
  have hf := f.finrank_range_add_finrank_ker
  have hm := (m.comp f).finrank_range_add_finrank_ker
  exact (Submodule.eq_of_le_of_finrank_le hLe (by omega)).symm

/-- Products with the common markers fix their whole row in the difference form. -/
theorem shared_markers_bound_difference_rank (D : V →ₗ[K] V →ₗ[K] K)
    (S U W T : Submodule K V) (hSpan : (U ⊔ W) ⊔ T = ⊤)
    (hU : ∀ x ∈ S, ∀ y ∈ U, D x y = 0)
    (hW : ∀ x ∈ S, ∀ y ∈ W, D x y = 0)
    (hT : ∀ x ∈ S, ∀ y ∈ T, D x y = 0) :
    finrank K D.range + finrank K S ≤ finrank K V := by
  have hKer : S ≤ D.ker := by
    intro x hx
    have hu : U ≤ (D x).ker := fun y hy => LinearMap.mem_ker.mpr (hU x hx y hy)
    have hw : W ≤ (D x).ker := fun y hy => LinearMap.mem_ker.mpr (hW x hx y hy)
    have ht : T ≤ (D x).ker := fun y hy => LinearMap.mem_ker.mpr (hT x hx y hy)
    have hTop : (⊤ : Submodule K V) ≤ (D x).ker :=
      hSpan ▸ sup_le (sup_le hu hw) ht
    apply LinearMap.mem_ker.mpr
    ext y
    exact LinearMap.mem_ker.mp (hTop (Submodule.mem_top : y ∈ (⊤ : Submodule K V)))
  calc
    finrank K D.range + finrank K S ≤ finrank K D.range + finrank K D.ker :=
      Nat.add_le_add_left (Submodule.finrank_mono hKer) _
    _ = finrank K V := D.finrank_range_add_finrank_ker

omit [FiniteDimensional K V] in
/-- Every null subspace of a product of two linear forms lies in a factor kernel. -/
theorem null_subspace_le_one_factor_kernel (a b : V →ₗ[K] K) (W : Submodule K V)
    (hn : ∀ x ∈ W, a x * b x = 0) : W ≤ a.ker ∨ W ≤ b.ker := by
  classical
  by_cases ha : W ≤ a.ker
  · exact Or.inl ha
  · right
    have hex : ∃ x ∈ W, a x ≠ 0 := by
      by_contra h
      apply ha
      intro x hx
      apply LinearMap.mem_ker.mpr
      by_contra hax
      exact h ⟨x, hx, hax⟩
    obtain ⟨x, hx, hax⟩ := hex
    intro y hy
    apply LinearMap.mem_ker.mpr
    by_contra hby
    have hbx : b x = 0 := (mul_eq_zero.mp (hn x hx)).resolve_left hax
    have hay : a y = 0 := (mul_eq_zero.mp (hn y hy)).resolve_right hby
    have hxy := hn (x + y) (W.add_mem hx hy)
    rw [map_add, map_add, hbx, hay, zero_add, add_zero] at hxy
    exact (mul_ne_zero hax hby) hxy

omit [FiniteDimensional K V] in
/-- The two pencils compose to a scalar for an idempotent spectral projection. -/
theorem complementary_pencil_action (E : V →ₗ[K] V) (hE : ∀ x, E (E x) = E x)
    (t : K) (x : V) :
    (t - 1) • (t • x - E x) + E (t • x - E x) = (t * (t - 1)) • x := by
  rw [smul_sub, smul_smul, map_sub, map_smul, hE]
  module

omit [FiniteDimensional K V] in
/-- Transport between the two pencil radicals preserves their ordinary forms up to this factor. -/
theorem complementary_pencil_pairing (g : V →ₗ[K] V →ₗ[K] K) (E : V →ₗ[K] V)
    (hE : ∀ x, E (E x) = E x) (hSelf : ∀ x y, g (E x) y = g x (E y))
    (t : K) (x y : V) (h : g (E x) y = t * g x y) :
    g (t • x - E x) (t • y - E y) = t * (1 - t) * g x y := by
  have hCross : g x (E y) = t * g x y := (hSelf x y).symm.trans h
  have hPair : g (E x) (E y) = t * g x y := by
    rw [← hSelf (E x) y, hE, h]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h, hCross, hPair]
  ring

omit [FiniteDimensional K V] in
/-- A hyperbolic pair identifies the isotropic chart with its affine coordinates. -/
theorem isotropic_affine_chart (g : V →ₗ[K] V →ₗ[K] K) (symm : ∀ x y, g x y = g y x)
    (x y u : V) (c : K) (hx : g x x = 0) (hy : g y y = 0) (hxy : g x y = 1)
    (hxu : g x u = 0) (hyu : g y u = 0) (hc : 2 * c = g u u) :
    let z := y + u - c • x
    g x z = 1 ∧ g z z = 0 := by
  have hyx : g y x = 1 := (symm y x).trans hxy
  have hux : g u x = 0 := (symm u x).trans hxu
  have huy : g u y = 0 := (symm u y).trans hyu
  dsimp only
  constructor
  · simp [hxy, hxu, hx]
  · simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hx, hy, hxy, hyx, hxu, hux, hyu, huy, ← hc]
    ring

omit [FiniteDimensional K V] in
/-- A transvection at the shared isotropic line preserves the ordinary pairing. -/
theorem isotropic_transvection_pairing (g : V →ₗ[K] V →ₗ[K] K)
    (symm : ∀ x y, g x y = g y x) (x u z w : V) (q : K)
    (hx : g x x = 0) (hxu : g x u = 0) (hq : 2 * q = g u u) :
    let move (v : V) := v + (g x v) • u - (g u v + q * g x v) • x
    g (move z) (move w) = g z w := by
  have hux : g u x = 0 := (symm u x).trans hxu
  dsimp only
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hx, hxu, hux, symm z x, symm z u, ← hq]
  ring

end FloodAsymmetryWindowKernelGluing
end

namespace FloodAsymmetryContactWindows

open Finset Matrix FloodAsymmetryContactSums FloodAsymmetryRootCount FloodAsymmetryRootFrame
  FloodAsymmetryFiberCover FloodAsymmetryWindowBalance FloodAsymmetrySharedTriangles
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V) (I : Finset (Fin 7))

/-- The window containing the common sites and the arm of the omitted group j. -/
def retained (I : Finset (Fin 7)) (j : I) : Finset (Fin 7) := insert j.val (univ \ I)

private theorem card_retained (hI : I.card = 3) (j : I) : (retained I j).card = 5 := by
  rw [retained, card_insert_of_notMem (by simp [j.property]), card_sdiff_of_subset (subset_univ I),
    card_univ, Fintype.card_fin, hI]

theorem arm_window_card (hI : I.card = 3) (j : I) :
    (windowExterior G hG z (retained I j)).card = 40 := by
  apply card_disjointExterior
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_retained I hI j]

private def putCommon (j : I) (s : Common G hG z I) : windowExterior G hG z (retained I j) :=
  ⟨s.val, mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr (by
    intro g hg hbad
    have h := disjoint_left.mp (mem_filter.mp s.property).2 hg
    exact (mem_sdiff.mp hbad).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,h⟩)))⟩⟩

private def putArm (j : I) (e : Bool) (a : Active I) : windowExterior G hG z (retained I j) :=
  ⟨mixed G hG z I a (j,e), mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr (by
    intro g hg hn
    rw [mixed_labelGroups, mem_insert, mem_singleton] at hg
    apply (mem_sdiff.mp hn).2
    rcases hg with rfl | rfl
    · exact mem_insert_of_mem a.1.property
    · exact mem_insert_self _ _)⟩⟩

/-- Two contact rows from a single arm are added for each active leaf. -/
def armMargin (j : I) (a : Active I) (s : Common G hG z I) : K :=
  ∑ e : Bool, contacts G hG z I K (.inl (a,(j,e))) s

/-- The target arm is omitted from every summand on the right. -/
def recoveredMargin (j : I) (a : Active I) (s : Common G hG z I) : K :=
  mixedMargin G hG z I K a s - ∑ k ∈ (univ : Finset I).erase j, armMargin G hG z I k a s

theorem recoveredMargin_eq (hI : I.card = 3) (j : I) (a : Active I) (s : Common G hG z I) :
    recoveredMargin G hG z I j a s = armMargin G hG z I j a s := by
  have h := mixed_contact_sum G hG z I K hI a s
  rw [Fintype.sum_prod_type] at h
  change (∑ k : I, armMargin G hG z I k a s) = mixedMargin G hG z I K a s at h
  have hs := sum_erase_add (s := (univ : Finset I)) (fun k => armMargin G hG z I k a s) (mem_univ j)
  unfold recoveredMargin
  linear_combination -h - hs

def commonForm : Matrix (Common G hG z I) (Common G hG z I) K :=
  (3 : K) • 1 - internal G hG z I K + of (fun _ _ => -1)

def recoveredCross (j : I) : Matrix (Common G hG z I) (Active I) K :=
  of (fun s a => -2 - recoveredMargin G hG z I j a s)

/-- Gram within the arm, evaluated on the eight sums of its two sites per active leaf. -/
def armForm (j : I) : Matrix (Active I) (Active I) K :=
  of (fun a b => ∑ e : Bool, ∑ f : Bool,
    windowMatrix G hG z (retained I j) (putArm G hG z I j e a) (putArm G hG z I j f b))

/-- The 32-coordinate compression uses the other arms for its mixed block. -/
def contactCompression (j : I) : Matrix (Common G hG z I ⊕ Active I) (Common G hG z I ⊕ Active I) K :=
  let P := commonForm G hG z I
  let F := recoveredCross G hG z I j
  fromBlocks P F Fᵀ (armForm G hG z I j)

private def selector {W S : Type*} [DecidableEq W] (f : S → W) : Matrix W S K :=
  (1 : Matrix W W K).submatrix id f

private theorem select_gram {W S T : Type*} [Fintype W] [DecidableEq W]
    (H : Matrix W W K) (f : S → W) (g : T → W) :
    (selector f)ᵀ * (H * selector g) = H.submatrix f g := by
  ext s t
  have hcol : H * selector g = H.submatrix id g := by
    simpa only [selector, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.mul_submatrix_one (Equiv.refl W) g H
  rw [hcol]
  simp [selector, Matrix.mul_apply, Matrix.one_apply, ite_mul]

set_option maxHeartbeats 1000000 in
private theorem restricted_core (j : I) :
    (windowMatrix G hG z (retained I j)).submatrix (putCommon G hG z I j) (putCommon G hG z I j) =
      commonForm G hG z I := by
  ext s t
  have he : putCommon G hG z I j s = putCommon G hG z I j t ↔ s = t :=
    ⟨fun hh => Subtype.ext (congrArg (fun v : windowExterior G hG z (retained I j) => v.val) hh), congrArg _⟩
  simp only [commonForm, windowMatrix, internal, submatrix_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Matrix.one_apply, he]
  rfl

set_option maxHeartbeats 1000000 in
private theorem core_arm_entry (j : I) (s : Common G hG z I) (a : Active I) (e : Bool) :
    windowMatrix G hG z (retained I j) (putCommon G hG z I j s) (putArm G hG z I j e a) =
      -1 - contacts G hG z I K (.inl (a,(j,e))) s := by
  have hn : putCommon G hG z I j s ≠ putArm G hG z I j e a := by
    intro he
    have hv := congrArg (fun v : windowExterior G hG z (retained I j) => v.val) he
    change s.val = mixed G hG z I a (j,e) at hv
    exact common_ne_mixed G hG z I s a (j,e) hv
  have hsym := congrFun (congrFun (show (G.adjMatrix K)ᵀ = G.adjMatrix K from G.transpose_adjMatrix)
    s.val.val) (mixed G hG z I a (j,e)).val
  simp only [windowMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hn,
    of_apply, smul_eq_mul, mul_zero, zero_sub, submatrix_apply]
  change -(G.adjMatrix K s.val.val (mixed G hG z I a (j,e)).val) + -1 =
    -1 - G.adjMatrix K (mixed G hG z I a (j,e)).val s.val.val
  rw [show G.adjMatrix K (mixed G hG z I a (j,e)).val s.val.val =
    G.adjMatrix K s.val.val (mixed G hG z I a (j,e)).val from hsym]
  ring

private theorem window_symmetric (j : I) :
    (windowMatrix G hG z (retained I j))ᵀ = windowMatrix G hG z (retained I j) := by
  simp only [windowMatrix, transpose_add, transpose_sub, transpose_smul, transpose_one,
    transpose_submatrix, G.transpose_adjMatrix]
  rfl

set_option maxHeartbeats 1200000 in
/-- Vectors in the actual window inducing the form reconstructed from the other arms. -/
theorem contactCompression_is_window_gram (hI : I.card = 3) (j : I) :
    ∃ T : Matrix (↥(windowExterior G hG z (retained I j))) (Common G hG z I ⊕ Active I) K,
      contactCompression G hG z I j = Tᵀ * (windowMatrix G hG z (retained I j) * T) := by
  let H := windowMatrix G hG z (retained I j)
  let f := putCommon G hG z I j
  let g := putArm G hG z I j
  let U := selector (g true) + selector (g false)
  have hCore : (selector f)ᵀ * (H * selector f) = commonForm G hG z I := by
    rw [select_gram]
    exact restricted_core G hG z I j
  have hCross : (selector f)ᵀ * (H * U) = recoveredCross G hG z I j := by
    dsimp only [U]
    rw [Matrix.mul_add, Matrix.mul_add, select_gram, select_gram]
    ext s a
    change (H (f s) (g true a) + H (f s) (g false a)) = -2 - recoveredMargin G hG z I j a s
    rw [recoveredMargin_eq G hG z I hI, armMargin, Fintype.sum_bool]
    dsimp only [H,f,g]
    rw [core_arm_entry, core_arm_entry]
    ring
  have hArm : Uᵀ * (H * U) = armForm G hG z I j := by
    dsimp only [U]
    rw [transpose_add, Matrix.add_mul]
    simp only [Matrix.mul_add, select_gram]
    ext a b
    simp only [armForm, of_apply, Fintype.sum_bool, Matrix.add_apply, submatrix_apply]
    rfl
  have hOther : Uᵀ * (H * selector f) = (recoveredCross G hG z I j)ᵀ := by
    rw [← hCross, transpose_mul, transpose_mul, transpose_transpose,
      show Hᵀ = H from window_symmetric G hG z I j, Matrix.mul_assoc]
  refine ⟨fromCols (selector f) U, ?_⟩
  change contactCompression G hG z I j = (fromCols (selector f) U)ᵀ * (H * fromCols (selector f) U)
  rw [transpose_fromCols, mul_fromCols, fromRows_mul_fromCols, hCore, hCross, hOther, hArm]
  rfl

theorem compression_rank_le_window (hI : I.card = 3) (j : I) :
    (contactCompression G hG z I j).rank ≤ (windowMatrix G hG z (retained I j)).rank := by
  obtain ⟨T, he⟩ := contactCompression_is_window_gram G hG z I hI j
  rw [he]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

private theorem contactCompression_transpose (hI : I.card = 3) (j : I) :
    (contactCompression G hG z I j)ᵀ = contactCompression G hG z I j := by
  obtain ⟨T, he⟩ := contactCompression_is_window_gram G hG z I hI j
  rw [he, transpose_mul, transpose_mul, transpose_transpose, window_symmetric, Matrix.mul_assoc]

/-- One nonzero determinant from the two other arms, the target interior and the common graph forces 32. -/
theorem window_rank_ge_32_of_contact_det (hI : I.card = 3) (j : I)
    (hDet : (contactCompression G hG z I j).det ≠ 0) :
    32 ≤ (windowMatrix G hG z (retained I j)).rank := by
  have h := compression_rank_le_window G hG z I hI j
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
  rw [rank_of_isUnit _ hu, Fintype.card_sum, (region_sizes G hG z I hI).1,
    (region_sizes G hG z I hI).2.1] at h
  exact h

/-- At global Seidel rank 36 all three reconstructed determinants must vanish. -/
theorem contact_det_zero_at_rank36 (hI : I.card = 3) (h36 : (seidel G).rank = 36) (j : I) :
    (contactCompression G hG z I j).det = 0 := by
  by_contra hd
  have h32 := window_rank_ge_32_of_contact_det G hG z I hI j hd
  have budget := windowExtension_rank_budget G hG z (retained I j) (card_retained I hI j)
  dsimp only at budget
  omega

/-- The columns on the common sites after appending the eight reconstructed pair sums. -/
def measuredColumns (j : I) :=
  fromRows (commonForm G hG z I) (recoveredCross G hG z I j)ᵀ

/-- This lower bound uses no edges internal to the target arm. -/
theorem double_column_rank_le (hI : I.card = 3) (j : I) :
    2 * (measuredColumns G hG z I j).rank ≤
      (windowMatrix G hG z (retained I j)).rank + (commonForm G hG z I).rank := by
  let M := contactCompression G hG z I j
  let f : Common G hG z I → Common G hG z I ⊕ Active I := Sum.inl
  have hSym : Mᵀ = M := contactCompression_transpose G hG z I hI j
  have hCol : M.submatrix id f = measuredColumns G hG z I j := by
    ext u s
    cases u <;> rfl
  have h := FloodAsymmetryKernelLift.symmetric_principal_rank_bound M hSym f
  rw [hCol] at h
  change 2 * (measuredColumns G hG z I j).rank ≤ M.rank + (commonForm G hG z I).rank at h
  exact h.trans (Nat.add_le_add_right (compression_rank_le_window G hG z I hI j) _)

theorem window_rank_ge_32_of_common_16 (hI : I.card = 3) (j : I)
    (hp : (commonForm G hG z I).rank = 16) (hc : (measuredColumns G hG z I j).rank = 24) :
    32 ≤ (windowMatrix G hG z (retained I j)).rank := by
  have h := double_column_rank_le G hG z I hI j
  omega

theorem measured_columns_le_23_at_rank36 (hI : I.card = 3) (j : I)
    (h36 : (seidel G).rank = 36) (hp : (commonForm G hG z I).rank = 16) :
    (measuredColumns G hG z I j).rank ≤ 23 := by
  have h := double_column_rank_le G hG z I hI j
  have hb := windowExtension_rank_budget G hG z (retained I j) (card_retained I hI j)
  dsimp only at hb
  omega

/-- With nonsingular common form, only an eight by eight determinant remains. -/
theorem contact_det_factorization (j : I) (hP : IsUnit (commonForm G hG z I).det) :
    let P := commonForm G hG z I
    let F := recoveredCross G hG z I j
    (contactCompression G hG z I j).det = P.det * (armForm G hG z I j - Fᵀ * P⁻¹ * F).det := by
  let P := commonForm G hG z I
  letI : Invertible P := P.invertibleOfIsUnitDet hP
  change (fromBlocks P _ _ _).det = P.det * _
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- For a prescribed contact block, a free symmetric arm can always be completed at the common rank. -/
theorem free_arm_completion_rank {S U : Type*} [Fintype S] [Fintype U] [DecidableEq S]
    (P : Matrix S S K) (F : Matrix S U K) (hP : IsUnit P.det) :
    (fromBlocks P F Fᵀ (Fᵀ * P⁻¹ * F)).rank = P.rank := by
  let N := fromBlocks P F Fᵀ (Fᵀ * P⁻¹ * F)
  have hFac : N = fromRows 1 (Fᵀ * P⁻¹) * fromCols P F := by
    rw [fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc Fᵀ P⁻¹ P,
      Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  apply le_antisymm
  · change N.rank ≤ P.rank
    rw [hFac, rank_of_isUnit P ((isUnit_iff_isUnit_det P).mpr hP)]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  · exact rank_submatrix_le N Sum.inl Sum.inl

private theorem bit_sites_ne (j : I) (a : Active I) :
    (mixed G hG z I a (j,true)).val ≠ (mixed G hG z I a (j,false)).val := by
  intro he
  have h : ((a, (j, true)) : Active I × Omitted I) = (a, (j, false)) :=
    mixed_injective G hG z I (Subtype.ext he)
  exact Bool.noConfusion (congrArg (fun p : Active I × Omitted I => p.2.2) h)

private theorem double_contact (hI : I.card = 3) (j : I) (a : Active I) (s : Common G hG z I)
    (hd : recoveredMargin G hG z I j a s = 2) :
    G.Adj (mixed G hG z I a (j,true)).val s.val.val ∧
      G.Adj (mixed G hG z I a (j,false)).val s.val.val := by
  rw [recoveredMargin_eq G hG z I hI, armMargin, Fintype.sum_bool] at hd
  change G.adjMatrix K (mixed G hG z I a (j,true)).val s.val.val +
    G.adjMatrix K (mixed G hG z I a (j,false)).val s.val.val = 2 at hd
  by_cases ht : G.Adj (mixed G hG z I a (j,true)).val s.val.val <;>
    by_cases hf : G.Adj (mixed G hG z I a (j,false)).val s.val.val
  · exact ⟨ht,hf⟩
  all_goals simp only [SimpleGraph.adjMatrix_apply, ht, hf, if_true, if_false, add_zero, zero_add] at hd
  all_goals first | exact False.elim ((by decide : (1 : K) ≠ 2) hd) | exact False.elim ((by decide : (0 : K) ≠ 2) hd)

private theorem active_ne_common_site (a : Active I) (s : Common G hG z I) :
    (FloodAsymmetryOppositeCut.selectedLabel G hG z (univ \ I) a).val ≠ s.val.val := by
  intro he
  exact ((mem_exterior G).mp s.val.property).2 (he ▸ fan_adj G _)

/-- A recovered double contact fixes the missing edge inside the target pair. -/
theorem arm_pair_nonadj_of_double (hI : I.card = 3) (j : I) (a : Active I) (s : Common G hG z I)
    (hd : recoveredMargin G hG z I j a s = 2) :
    ¬ G.Adj (mixed G hG z I a (j,true)).val (mixed G hG z I a (j,false)).val := by
  intro he
  obtain ⟨ht,hf⟩ := double_contact G hG z I hI j a s hd
  have h := FloodGraphFoundation.adjacent_common_unique G hG he
    (mixed_adj_active G hG z I a (j,true)) (mixed_adj_active G hG z I a (j,false)) ht hf
  exact active_ne_common_site G hG z I a s h

/-- At most one common site can give the value two to a specified pair in the recovered arm. -/
theorem double_contact_unique (hI : I.card = 3) (j : I) (a : Active I) (s t : Common G hG z I)
    (hs : recoveredMargin G hG z I j a s = 2) (ht : recoveredMargin G hG z I j a t = 2) : s = t := by
  let u := (mixed G hG z I a (j,true)).val
  let v := (mixed G hG z I a (j,false)).val
  let l := (FloodAsymmetryOppositeCut.selectedLabel G hG z (univ \ I) a).val
  let N := FloodGraphFoundation.commons G u v
  have hc : N.card = 2 := (FloodGraphFoundation.commons_card G u v).trans
    (hG.of_not_adj (bit_sites_ne G hG z I j a) (arm_pair_nonadj_of_double G hG z I hI j a s hs))
  have hl : l ∈ N := (FloodGraphFoundation.mem_commons G).mpr
    ⟨mixed_adj_active G hG z I a (j,true), mixed_adj_active G hG z I a (j,false)⟩
  have hs' : s.val.val ∈ N := (FloodGraphFoundation.mem_commons G).mpr (double_contact G hG z I hI j a s hs)
  have ht' : t.val.val ∈ N := (FloodGraphFoundation.mem_commons G).mpr (double_contact G hG z I hI j a t ht)
  have hp : ({l,s.val.val} : Finset V) = N :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hl, hs'])
      (by rw [hc, Finset.card_pair (active_ne_common_site G hG z I a s)])
  rw [← hp, mem_insert, mem_singleton] at ht'
  exact Subtype.ext (Subtype.ext ((ht'.resolve_left (Ne.symm (active_ne_common_site G hG z I a t))).symm))

/-- Double contacts read the corresponding diagonal of the eight-dimensional arm form. -/
theorem armForm_diagonal_of_double (hI : I.card = 3) (j : I) (a : Active I) (s : Common G hG z I)
    (hd : recoveredMargin G hG z I j a s = 2) : armForm G hG z I j a a = 2 := by
  let t := putArm G hG z I j true a
  let f := putArm G hG z I j false a
  have ht : t ≠ f := by
    intro he
    exact bit_sites_ne G hG z I j a (congrArg (fun v : windowExterior G hG z (retained I j) => v.val.val) he)
  have ha : ¬ G.Adj t.val.val f.val.val := arm_pair_nonadj_of_double G hG z I hI j a s hd
  have hb : ¬ G.Adj f.val.val t.val.val := fun h => ha h.symm
  simp only [armForm, of_apply, Fintype.sum_bool]
  change (windowMatrix G hG z (retained I j) t t + windowMatrix G hG z (retained I j) t f) +
    (windowMatrix G hG z (retained I j) f t + windowMatrix G hG z (retained I j) f f) = 2
  simp only [windowMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    of_apply, Matrix.one_apply, submatrix_apply, SimpleGraph.adjMatrix_apply,
    G.loopless.irrefl, if_false, if_true, ht, ht.symm, ha, hb]
  decide

/-- The common data predict the action of every paired arm on zero-variance lifts.
Five is the inverse of three in the coefficient field. -/
def meanCross : Matrix (Active I) (Common G hG z I) K :=
  of (fun a s => -2 - 5 * mixedMargin G hG z I K a s)

private theorem cast_mixed_action (F : Type*) [CommRing F] (a : Active I) (b : Omitted I)
    (v : Common G hG z I → ℤ) :
    (contacts G hG z I F *ᵥ fun s => (v s : F)) (.inl (a,b)) =
      (((contacts G hG z I ℤ *ᵥ v) (.inl (a,b)) : ℤ) : F) := by
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro s _
  change G.adjMatrix F (mixed G hG z I a b).val s.val.val * _ =
    ((G.adjMatrix ℤ (mixed G hG z I a b).val s.val.val : ℤ) : F) * _
  by_cases h : G.Adj (mixed G hG z I a b).val s.val.val <;> simp [SimpleGraph.adjMatrix_apply, h]

private theorem equal_mixed_action_mod_seven (hI : I.card = 3) (a : Active I) (b c : Omitted I)
    (v : Common G hG z I → ℤ) (hv : contactEnergy G hG z I (fun s => (v s : ℚ)) = 0) :
    (contacts G hG z I K *ᵥ fun s => (v s : K)) (.inl (a,b)) =
      (contacts G hG z I K *ᵥ fun s => (v s : K)) (.inl (a,c)) := by
  have h := ((contactEnergy_nonneg_and_zero_iff G hG z I hI _).2.mp hv).1
  have he := (h a b).trans (h a c).symm
  rw [cast_mixed_action, cast_mixed_action] at he
  have hInt : (contacts G hG z I ℤ *ᵥ v) (.inl (a,b)) = (contacts G hG z I ℤ *ᵥ v) (.inl (a,c)) := by
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (6 : ℚ) ≠ 0) he)
  rw [cast_mixed_action, cast_mixed_action, hInt]

theorem meanCross_action (hI : I.card = 3) (j : I)
    (v : Common G hG z I → ℤ) (hv : contactEnergy G hG z I (fun s => (v s : ℚ)) = 0) :
    (recoveredCross G hG z I j)ᵀ *ᵥ (fun s => (v s : K)) =
      meanCross G hG z I *ᵥ (fun s => (v s : K)) := by
  let w := fun s => (v s : K)
  let X := contacts G hG z I K
  funext a
  let y := (X *ᵥ w) (.inl (a,(j,true)))
  have hc (b : Omitted I) : (X *ᵥ w) (.inl (a,b)) = y :=
    equal_mixed_action_mod_seven G hG z I hI a b (j,true) v hv
  have hSix := (region_sizes G hG z I hI).2.2.1
  have hm : mixedMargin G hG z I K a ⬝ᵥ w = 6 * y := by
    have he := (sum_row_actions (X.submatrix (fun b => .inl (a,b)) id) w).symm
    change (fun s => ∑ b, contacts G hG z I K (.inl (a,b)) s) ⬝ᵥ w =
      ∑ b : Omitted I, (X *ᵥ w) (.inl (a,b)) at he
    simpa only [mixed_contact_sum G hG z I K hI, hc, sum_const, card_univ, hSix, nsmul_eq_mul, Nat.cast_ofNat] using he
  have ha : armMargin G hG z I j a ⬝ᵥ w = 2 * y := by
    have he := (sum_row_actions (X.submatrix (fun e => .inl (a,(j,e))) id) w).symm
    change armMargin G hG z I j a ⬝ᵥ w = ∑ e : Bool, (X *ᵥ w) (.inl (a,(j,e))) at he
    simpa only [hc, Fintype.sum_bool, two_mul] using he
  have hFive : (5 : K) * 6 = 2 := by decide
  have hVal : armMargin G hG z I j a ⬝ᵥ w = 5 * (mixedMargin G hG z I K a ⬝ᵥ w) := by
    rw [ha, hm, ← mul_assoc, hFive]
  change (∑ s, (-2 - recoveredMargin G hG z I j a s) * w s) =
    ∑ s, (-2 - 5 * mixedMargin G hG z I K a s) * w s
  simp only [recoveredMargin_eq G hG z I hI, sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  exact congrArg (_ - ·) hVal

private theorem block_witness_bound {S A U : Type*} [Fintype S] [Fintype A] [Fintype U]
    (M : Matrix (S ⊕ A) (S ⊕ A) K) (hs : Mᵀ = M) (Z : Matrix S U K)
    (hz : M.submatrix Sum.inl Sum.inl * Z = 0) :
    (M.submatrix Sum.inl Sum.inl).rank + 2 * (M.submatrix Sum.inr Sum.inl * Z).rank ≤ M.rank := by
  let P := M.submatrix Sum.inl Sum.inl
  let B := M.submatrix id Sum.inl
  have hRange : (B * Z).mulVecLin.range ≤ (B.mulVecLin.domRestrict P.mulVecLin.ker).range := by
    rintro _ ⟨v,rfl⟩
    have h0 : Z *ᵥ v ∈ P.mulVecLin.ker := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec,
        show P * Z = 0 from hz, zero_mulVec]
    exact ⟨⟨Z *ᵥ v,h0⟩, mulVec_mulVec v B Z⟩
  have hDim := Submodule.finrank_mono hRange
  change (B * Z).rank ≤ _ at hDim
  have he : M.submatrix Sum.inr Sum.inl * Z = (B * Z).submatrix Sum.inr id := by
    rw [Matrix.submatrix_mul B Z Sum.inr id id Function.bijective_id]
    rfl
  have hRows := rank_submatrix_le (B * Z) Sum.inr id
  rw [← he] at hRows
  have hh := FloodAsymmetryKernelLift.symmetric_principal_rank_with_kernel_failures M hs (Sum.inl : S → S ⊕ A)
  change P.rank + 2 * Module.finrank K (B.mulVecLin.domRestrict P.mulVecLin.ker).range ≤ M.rank at hh
  change P.rank + 2 * _ ≤ M.rank
  omega

/-- From the common graph alone, independent mean responses of integral lifts pair with
the common radical in each of the three windows. -/
theorem window_rank_from_zero_energy_lifts {U : Type*} [Fintype U] (hI : I.card = 3)
    (W : Matrix (Common G hG z I) U ℤ)
    (hE : ∀ u, contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0) (j : I) :
    (commonForm G hG z I).rank + 2 * (meanCross G hG z I * W.map (fun n => (n : K))).rank ≤
      (windowMatrix G hG z (retained I j)).rank := by
  let Z := W.map (fun n => (n : K))
  let M := contactCompression G hG z I j
  have hSym : Mᵀ = M := contactCompression_transpose G hG z I hI j
  have hh := block_witness_bound M hSym Z hP
  change (commonForm G hG z I).rank + 2 * ((recoveredCross G hG z I j)ᵀ * Z).rank ≤ M.rank at hh
  have hm : (recoveredCross G hG z I j)ᵀ * Z = meanCross G hG z I * Z := by
    ext a u
    exact congrFun (meanCross_action G hG z I hI j (fun s => W s u) (hE u)) a
  rw [hm] at hh
  exact hh.trans (compression_rank_le_window G hG z I hI j)

/-- The estimate from the eight common-data responses reaches 32 exactly in the 16 plus twice 8 case. -/
theorem mean_bound_reaches_32_iff {U : Type*} [Fintype U] (hI : I.card = 3)
    (Z : Matrix (Common G hG z I) U K) (hZ : commonForm G hG z I * Z = 0) :
    let p := (commonForm G hG z I).rank
    let k := (meanCross G hG z I * Z).rank
    32 ≤ p + 2*k ↔ p = 16 ∧ k = 8 := by
  let P := commonForm G hG z I
  let B := meanCross G hG z I
  have hker : Z.mulVecLin.range ≤ P.mulVecLin.ker := by
    rintro _ ⟨u,rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, show P * Z = 0 from hZ,
      zero_mulVec]
  have hdim := Submodule.finrank_mono hker
  change Z.rank ≤ Module.finrank K P.mulVecLin.ker at hdim
  have hn := P.mulVecLin.finrank_range_add_finrank_ker
  change P.rank + Module.finrank K P.mulVecLin.ker = _ at hn
  rw [Module.finrank_fintype_fun_eq_card, (region_sizes G hG z I hI).1] at hn
  have hk := rank_mul_le_right B Z
  have ha := rank_le_card_height (B * Z)
  rw [(region_sizes G hG z I hI).2.1] at ha
  change 32 ≤ P.rank + 2 * (B * Z).rank ↔ P.rank = 16 ∧ (B * Z).rank = 8
  omega

theorem eight_mean_responses_force_every_window {U : Type*} [Fintype U] (hI : I.card = 3)
    (W : Matrix (Common G hG z I) U ℤ)
    (hE : ∀ u, contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0)
    (hp : (commonForm G hG z I).rank = 16)
    (hk : (meanCross G hG z I * W.map (fun n => (n : K))).rank = 8) (j : I) :
    32 ≤ (windowMatrix G hG z (retained I j)).rank := by
  have h := window_rank_from_zero_energy_lifts G hG z I hI W hE hP j
  omega

/-- At rank 36 the nine contact sums leave at most seven independent such responses when p is 16. -/
theorem mean_response_rank_le_seven_at_rank36 {U : Type*} [Fintype U] (hI : I.card = 3)
    (W : Matrix (Common G hG z I) U ℤ)
    (hE : ∀ u, contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0)
    (hp : (commonForm G hG z I).rank = 16) (h36 : (seidel G).rank = 36) :
    (meanCross G hG z I * W.map (fun n => (n : K))).rank ≤ 7 := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
  let j : I := ⟨i,hi⟩
  have h := window_rank_from_zero_energy_lifts G hG z I hI W hE hP j
  have hb := windowExtension_rank_budget G hG z (retained I j) (card_retained I hI j)
  dsimp only at hb
  omega

/-- The mean response is the average of the three paired arm responses on every column. -/
theorem recoveredCross_sum (hI : I.card = 3) :
    (∑ j : I, (recoveredCross G hG z I j)ᵀ) = (3 : K) • meanCross G hG z I := by
  ext a s
  have hm := mixed_contact_sum G hG z I K hI a s
  rw [Fintype.sum_prod_type] at hm
  change (∑ j : I, armMargin G hG z I j a s) = _ at hm
  simp only [Matrix.sum_apply, transpose_apply, recoveredCross, of_apply, recoveredMargin_eq G hG z I hI,
    Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_coe, hI, nsmul_eq_mul,
    Nat.cast_ofNat, Matrix.smul_apply, meanCross, smul_eq_mul, hm]
  rw [mul_sub, ← mul_assoc, show (3 : K)*5 = 1 by decide, one_mul]

private theorem det_sum_one_varying_column {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J]
    (L : Matrix A A K) (N : J → Matrix A A K) (c : A)
    (hcol : ∀ j b, b ≠ c → ∀ a, N j a b = L a b)
    (hs : (∑ j, N j) = (3 : K) • L) :
    (∑ j, (N j).det) = 3 * L.det := by
  let d : (A → K) →ₗ[K] K :=
    { toFun := fun v => (L.updateCol c v).det
      map_add' := det_updateCol_add L c
      map_smul' := det_updateCol_smul L c }
  have hu (j) : L.updateCol c (fun a => N j a c) = N j := by
    ext a b
    by_cases h : b = c
    · subst b
      simp
    · simp [Matrix.updateCol, h, hcol j b h a]
  have he : (∑ j, fun a => N j a c) = (3 : K) • (fun a => L a c) := by
    funext a
    simpa only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply] using
      congrFun (congrFun hs a) c
  have h := congrArg d he
  rw [map_sum, map_smul] at h
  change (∑ j, (L.updateCol c (fun a => N j a c)).det) = 3 * (L.updateCol c (fun a => L a c)).det at h
  simpa only [hu, Matrix.updateCol_eq_self] using h

/-- Seven columns of zero variance suffice for the sum of the three determinants;
the eighth column may have arbitrary variance. All entries on the right are common data. -/
theorem seven_lift_det_sum (hI : I.card = 3) (c : Active I)
    (W : Matrix (Common G hG z I) (Active I) ℤ)
    (hE : ∀ u, u ≠ c → contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0) :
    let Z := W.map (fun n => (n : K))
    (∑ j : I, ((recoveredCross G hG z I j)ᵀ * Z).det) = 3 * (meanCross G hG z I * Z).det := by
  let Z := W.map (fun n => (n : K))
  apply det_sum_one_varying_column (meanCross G hG z I * Z) (fun j : I => (recoveredCross G hG z I j)ᵀ * Z) c
  · intro j u h a
    exact congrFun (meanCross_action G hG z I hI j (fun s => W s u) (hE u h)) a
  · rw [← Matrix.sum_mul, recoveredCross_sum G hG z I hI, Matrix.smul_mul]

/-- A common determinant with only seven zero-variance lifts forces at least one 40-site window to rank 32. -/
theorem exists_window_rank_ge_32_of_seven_lifts (hI : I.card = 3) (c : Active I)
    (W : Matrix (Common G hG z I) (Active I) ℤ)
    (hE : ∀ u, u ≠ c → contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0)
    (hp : (commonForm G hG z I).rank = 16)
    (hd : (meanCross G hG z I * W.map (fun n => (n : K))).det ≠ 0) :
    ∃ j : I, 32 ≤ (windowMatrix G hG z (retained I j)).rank := by
  let Z := W.map (fun n => (n : K))
  let N (j : I) := (recoveredCross G hG z I j)ᵀ * Z
  have hs := seven_lift_det_sum G hG z I hI c W hE
  change (∑ j : I, (N j).det) = 3 * (meanCross G hG z I * Z).det at hs
  obtain ⟨j,hj⟩ : ∃ j : I, (N j).det ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero (by decide : (3 : K) ≠ 0) hd) ((Finset.sum_eq_zero (fun j _ => h j)).symm.trans hs).symm
  let M := contactCompression G hG z I j
  have hSym : Mᵀ = M := contactCompression_transpose G hG z I hI j
  have hh := block_witness_bound M hSym Z hP
  change (commonForm G hG z I).rank + 2 * (N j).rank ≤ M.rank at hh
  rw [hp, rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj)),
    (region_sizes G hG z I hI).2.1] at hh
  exact ⟨j, hh.trans (compression_rank_le_window G hG z I hI j)⟩

theorem seven_lift_det_zero_at_rank36 (hI : I.card = 3) (c : Active I)
    (W : Matrix (Common G hG z I) (Active I) ℤ)
    (hE : ∀ u, u ≠ c → contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0)
    (hp : (commonForm G hG z I).rank = 16) (h36 : (seidel G).rank = 36) :
    (meanCross G hG z I * W.map (fun n => (n : K))).det = 0 := by
  by_contra hd
  obtain ⟨j,hj⟩ := exists_window_rank_ge_32_of_seven_lifts G hG z I hI c W hE hP hp hd
  have hb := windowExtension_rank_budget G hG z (retained I j) (card_retained I hI j)
  dsimp only at hb
  omega

private theorem incidence_row_six (hI : I.card = 3) (a : Active I) :
    (∑ s, incidence G hG z I K a s) = 6 := by
  have h := FloodAsymmetryOppositeCut.oppositeIncidence_row_sum G hG z (univ \ I) a
  have hComp : (univ \ (univ \ I)) = I := by ext; simp
  dsimp only at h
  rw [hComp, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hI] at h
  exact h.trans (by decide)

/-- On the raw common radical the mean response is an invertible change of the eight fan coordinates. -/
theorem mean_on_common_radical (hI : I.card = 3) (w : Common G hG z I → K)
    (hw : commonForm G hG z I *ᵥ w = 0) (a : Active I) :
    3 * (meanCross G hG z I *ᵥ w) a = 4 * (incidence G hG z I K *ᵥ w) a +
      (incidence G hG z I K *ᵥ w) (partner a) := by
  let B := incidence G hG z I K
  let D := internal G hG z I K
  let u : K := ∑ s, w s
  have hD (s) : (D *ᵥ w) s = 3*w s - u := by
    rw [commonForm, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at hw
    have h := congrFun hw s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hc : ((of (fun _ _ : Common G hG z I => (-1 : K))) *ᵥ w) s = -u := by
      simp [mulVec, dotProduct, u]
    rw [hc] at h
    change 3 * w s - (D *ᵥ w) s + -u = 0 at h
    linear_combination -h
  have hBD : ((B * D) *ᵥ w) a = 3*(B *ᵥ w) a - 6*u := by
    rw [← mulVec_mulVec]
    change (∑ s, B a s * ((D *ᵥ w) s)) = 3 * (∑ s, B a s * w s) - 6*u
    simp_rw [hD, mul_sub, mul_left_comm (B a _) (3 : K), sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, show (∑ s, B a s) = 6 from incidence_row_six G hG z I hI a]
  have hm : mixedMargin G hG z I K a ⬝ᵥ w =
      2*u - (B *ᵥ w) a - (B *ᵥ w) (partner a) - ((B * D) *ᵥ w) a := by
    simp only [mixedMargin, dotProduct, sub_mul, sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hY : (meanCross G hG z I *ᵥ w) a = (-2)*u - 5 * (mixedMargin G hG z I K a ⬝ᵥ w) := by
    simp only [meanCross, mulVec, of_apply, dotProduct, sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hY, hm, hBD]
  change 3 * (-2 * u - 5 * (2 * u - (B *ᵥ w) a - (B *ᵥ w) (partner a) - (3*(B *ᵥ w) a - 6*u))) =
    4*(B *ᵥ w) a + (B *ᵥ w) (partner a)
  linear_combination (-18*u + 8*(B *ᵥ w) a + 2*(B *ᵥ w) (partner a)) * (by decide : (7 : K) = 0)

theorem mean_zero_iff_incidence_zero (hI : I.card = 3) (w : Common G hG z I → K)
    (hw : commonForm G hG z I *ᵥ w = 0) :
    meanCross G hG z I *ᵥ w = 0 ↔ incidence G hG z I K *ᵥ w = 0 := by
  let b := incidence G hG z I K *ᵥ w
  have h := mean_on_common_radical G hG z I hI w hw
  constructor
  · intro hz
    funext a
    have ha := h a
    have hm := h (partner a)
    rw [hz, partner_partner] at hm
    rw [hz] at ha
    change 3 * 0 = 4*b a + b (partner a) at ha
    change 3 * 0 = 4*b (partner a) + b a at hm
    change b a = 0
    linear_combination hm - 4*ha - (2*b a) * (by decide : (7 : K) = 0)
  · intro hb
    funext a
    have ha := h a
    rw [hb] at ha
    simpa only [Pi.zero_apply, mul_zero, add_zero,
      mul_eq_zero, or_iff_right (by decide : (3 : K) ≠ 0)] using ha

theorem mean_rank_eq_incidence_rank {U : Type*} [Fintype U] (hI : I.card = 3)
    (Z : Matrix (Common G hG z I) U K) (hz : commonForm G hG z I * Z = 0) :
    (meanCross G hG z I * Z).rank = (incidence G hG z I K * Z).rank := by
  let M := meanCross G hG z I * Z
  let N := incidence G hG z I K * Z
  have he : M.mulVecLin.ker = N.mulVecLin.ker := by
    ext x
    change M *ᵥ x = 0 ↔ N *ᵥ x = 0
    simp only [M,N,← mulVec_mulVec]
    apply mean_zero_iff_incidence_zero G hG z I hI
    rw [mulVec_mulVec, hz, zero_mulVec]
  have hM := M.mulVecLin.finrank_range_add_finrank_ker
  have hN := N.mulVecLin.finrank_range_add_finrank_ker
  rw [he, ← Matrix.rank] at hM
  rw [← Matrix.rank] at hN
  change M.rank = N.rank
  omega

/-- An eight by eight determinant of the active labels is enough in the seven-lift criterion. -/
theorem seven_lifts_with_independent_labels (hI : I.card = 3) (c : Active I)
    (W : Matrix (Common G hG z I) (Active I) ℤ)
    (hE : ∀ u, u ≠ c → contactEnergy G hG z I (fun s => (W s u : ℚ)) = 0)
    (hP : commonForm G hG z I * W.map (fun n => (n : K)) = 0)
    (hp : (commonForm G hG z I).rank = 16)
    (hb : (incidence G hG z I K * W.map (fun n => (n : K))).det ≠ 0) :
    ∃ j : I, 32 ≤ (windowMatrix G hG z (retained I j)).rank := by
  let Z := W.map (fun n => (n : K))
  let B := incidence G hG z I K
  let Y := meanCross G hG z I
  have hi : Function.Injective (B * Z).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb))
  apply exists_window_rank_ge_32_of_seven_lifts G hG z I hI c W hE hP hp
  apply isUnit_iff_ne_zero.mp
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have h0 : (Y * Z) *ᵥ (x - y) = 0 := by rw [mulVec_sub, show (Y * Z) *ᵥ x = (Y * Z) *ᵥ y from he, sub_self]
  have hp0 : commonForm G hG z I *ᵥ (Z *ᵥ (x - y)) = 0 := by rw [mulVec_mulVec, hP, zero_mulVec]
  rw [← mulVec_mulVec] at h0
  have hb0 := (mean_zero_iff_incidence_zero G hG z I hI _ hp0).mp h0
  apply sub_eq_zero.mp
  apply hi
  rw [mulVec_zero, ← mulVec_mulVec]
  exact hb0

end
end FloodAsymmetryContactWindows
