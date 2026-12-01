/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import FloodAsymmetryThreeTriangles
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef

section

/-!
# Label balances in the common exterior of two triangles

With five available fan pairs, the difference between the corrected
forty-vertex window and the fan Schur block is a form of rank nine
factored through the ten available labels.
-/

namespace FloodAsymmetryWindowBalance

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles FloodAsymmetryOppositeCut
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The form on labels contributed when only the two selected
triangles are eliminated. -/
private def labelForm (I : Finset (Fin 7)) : Matrix (I × Bool) (I × Bool) K :=
  of fun a b => 3 * (if a = b then 1 else 0) + (if partner a = b then 1 else 0) + 1

/-- Five fan groups remain after omitting a pair of distinct groups. -/
theorem card_compl_fanPair {i j : Fin 7} (hij : i ≠ j) :
    ((univ : Finset (Fin 7)) \ {i, j}).card = 5 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin, card_pair hij]

private theorem labelForm_transpose (I : Finset (Fin 7)) : (labelForm I)ᵀ = labelForm I := by
  ext a b
  have hPair : partner b = a ↔ partner a = b := by
    constructor <;> intro h <;> rw [← h, partner_partner]
  by_cases hab : a = b
  · subst b
    rfl
  · have hba : b ≠ a := fun h => hab h.symm
    simp only [labelForm, transpose_apply, of_apply, if_neg hab, if_neg hba, hPair]

private theorem labelForm_mulVec (I : Finset (Fin 7)) (x : I × Bool → K) (a : I × Bool) :
    (labelForm I *ᵥ x) a = 3 * x a + x (partner a) + ∑ t, x t := by
  change (∑ t, (3 * (if a = t then (1 : K) else 0) + (if partner a = t then 1 else 0) + 1) * x t) = _
  simp_rw [add_mul, mul_assoc, ite_mul, zero_mul, one_mul, sum_add_distrib]
  simp

private theorem card_labels_of_five {I : Finset (Fin 7)} (hI : I.card = 5) :
    Fintype.card (I × Bool) = 10 := by
  simp [Fintype.card_prod, Fintype.card_coe, hI]

private theorem labelForm_mulVec_eq_zero_iff {I : Finset (Fin 7)} (hI : I.card = 5)
    (x : I × Bool → K) :
    labelForm I *ᵥ x = 0 ↔ ∃ c : K, x = Function.const _ c := by
  constructor
  · intro hx
    have hRow (a : I × Bool) : 3 * x a + x (partner a) + (∑ t, x t) = 0 := by
      simpa only [labelForm_mulVec, Pi.zero_apply] using congrFun hx a
    have hPartner (a : I × Bool) : x (partner a) = x a := by
      have h := hRow (partner a)
      rw [partner_partner] at h
      have hTwo : (2 : K) * (x (partner a) - x a) = 0 := by linear_combination h - hRow a
      exact sub_eq_zero.mp ((mul_eq_zero.mp hTwo).resolve_left (by decide))
    refine ⟨-2 * ∑ t, x t, ?_⟩
    funext a
    have h := hRow a
    rw [hPartner a] at h
    change x a = -2 * ∑ t, x t
    have hEight : (8 : K) = 1 := by decide
    linear_combination 2 * h - hEight * x a
  · rintro ⟨c, rfl⟩
    funext a
    rw [labelForm_mulVec]
    simp only [Function.const_apply, sum_const, card_univ, card_labels_of_five hI, nsmul_eq_mul,
      Pi.zero_apply]
    rw [show ((10 : ℕ) : K) = -4 by decide]
    ring

private theorem labelForm_rank {I : Finset (Fin 7)} (hI : I.card = 5) :
    (labelForm I).rank = 9 := by
  let c : K →ₗ[K] (I × Bool → K) := LinearMap.pi (fun _ => LinearMap.id)
  have hEmpty : Nonempty (I × Bool) := Fintype.card_pos_iff.mp (by rw [card_labels_of_five hI]; decide)
  have hInj : Function.Injective c := by
    intro x y he
    obtain ⟨a⟩ := hEmpty
    exact congrFun he a
  have hKer : (labelForm I).mulVecLin.ker = c.range := by
    ext x
    rw [LinearMap.mem_ker]
    exact (labelForm_mulVec_eq_zero_iff hI x).trans
      ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  have h := LinearMap.finrank_range_add_finrank_ker (labelForm I).mulVecLin
  rw [← Matrix.rank, hKer, LinearMap.finrank_range_of_inj hInj, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, card_labels_of_five hI] at h
  omega

private theorem mul_coordinate_inclusion {R S W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix R W K) (f : S → W) :
    A * (1 : Matrix W W K).submatrix id f = A.submatrix id f := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl W) f A

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- Exterior vertices whose two label groups are among the retained pairs. -/
abbrev windowExterior (I : Finset (Fin 7)) : Finset (Outer G z) :=
  disjointExterior G z hG (Finset.univ \ I)

/-- The window matrix in exterior coordinates, with the correction
for eliminating two triangles. -/
def windowMatrix (I : Finset (Fin 7)) :
    Matrix (↥(windowExterior G hG z I)) (↥(windowExterior G hG z I)) K :=
  (3 : K) • 1 - (G.adjMatrix K).submatrix (fun u => u.val.val) (fun u => u.val.val) + of (fun _ _ => -1)

/-- Incidence between the available labels and the vertices of the window. -/
abbrev windowIncidence (I : Finset (Fin 7)) :
    Matrix (I × Bool) (↥(windowExterior G hG z I)) K :=
  selectedFanIncidence G hG z I (windowExterior G hG z I)

/-- The label part of the equations for extending a window kernel. -/
def windowLabelEquations (I : Finset (Fin 7)) :
    Matrix (I × Bool) (↥(windowExterior G hG z I)) K :=
  labelForm I * windowIncidence G hG z I

/-- Correction from the full fan Schur block to the two-triangle window. -/
def windowLabelCorrection (I : Finset (Fin 7)) :
    Matrix (↥(windowExterior G hG z I)) (↥(windowExterior G hG z I)) K :=
  (windowIncidence G hG z I)ᵀ * windowLabelEquations G hG z I

private theorem selectedLabel_partner (I : Finset (Fin 7)) (a : I × Bool) :
    selectedLabel G hG z I (partner a) = (fanPairing G hG z).partner (selectedLabel G hG z I a) := by
  simpa [selectedLabel, partner] using (fanCoords_partner G hG z a.1.val a.2).symm

private theorem windowIncidence_column_sum (I : Finset (Fin 7)) (u : windowExterior G hG z I) :
    (∑ a, windowIncidence G hG z I a u) = 2 := by
  have hu := congrFun (oppositeIncidence_column_sum G hG z I) u
  simpa only [mulVec, dotProduct, transpose_apply, Pi.one_apply, mul_one, Function.const_apply] using hu

private theorem windowLabelEquations_apply (I : Finset (Fin 7)) (a : I × Bool)
    (u : windowExterior G hG z I) :
    windowLabelEquations G hG z I a u =
      3 * fanIncidence G z (selectedLabel G hG z I a) u.val +
        fanIncidence G z ((fanPairing G hG z).partner (selectedLabel G hG z I a)) u.val + 2 := by
  change (labelForm I *ᵥ fun b => windowIncidence G hG z I b u) a = _
  rw [labelForm_mulVec, windowIncidence_column_sum, show windowIncidence G hG z I a u =
    fanIncidence G z (selectedLabel G hG z I a) u.val from rfl]
  change _ + fanIncidence G z (selectedLabel G hG z I (partner a)) u.val + 2 = _
  rw [selectedLabel_partner]

private theorem windowMatrix_apply_gram (I : Finset (Fin 7)) (u v : windowExterior G hG z I) :
    windowMatrix G hG z I u v = gram G u.val.val v.val - 5 := by
  have hEq : u.val.val = v.val.val ↔ u = v := ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
  simp only [windowMatrix, FloodAsymmetrySharedTriangles.gram, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply, of_apply, hEq, smul_eq_mul]
  ring

theorem windowMatrix_eq_schur_add_correction (I : Finset (Fin 7)) :
    let W := windowExterior G hG z I
    windowMatrix G hG z I = exteriorSchurOn G z W W + windowLabelCorrection G hG z I := by
  dsimp only
  ext u v
  obtain ⟨a, b, hab, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG u.val)
  obtain ⟨i, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I u a (by simp [hLabels])
  obtain ⟨j, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I u b (by simp [hLabels])
  have hij : i ≠ j := fun he => hab (congrArg (selectedLabel G hG z I) he)
  have hC : windowLabelCorrection G hG z I u v =
      windowLabelEquations G hG z I i v + windowLabelEquations G hG z I j v :=
    oppositeIncidence_transpose_apply G hG z I u i j hij hLabels
      (fun a => windowLabelEquations G hG z I a v)
  rw [windowMatrix_apply_gram, Matrix.add_apply, hC, windowLabelEquations_apply,
    windowLabelEquations_apply]
  change _ = exteriorSchur G z u.val v.val + _
  rw [exteriorSchur_entry_of_labels G z hG u.val v.val _ _ hab hLabels]
  have hField : (4 : K) = -3 := by decide
  linear_combination -hField

private theorem windowIncidence_surjective {I : Finset (Fin 7)} (hI : 3 ≤ I.card) :
    Function.Surjective (windowIncidence G hG z I).mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, show (windowIncidence G hG z I).rank = 2 * I.card from
    oppositeIncidence_rank G hG z I hI, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm]

private theorem windowIncidence_transpose_injective {I : Finset (Fin 7)} (hI : 3 ≤ I.card) :
    Function.Injective (windowIncidence G hG z I)ᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot]
  have h := LinearMap.finrank_range_add_finrank_ker (windowIncidence G hG z I)ᵀ.mulVecLin
  rw [← Matrix.rank, rank_transpose, show (windowIncidence G hG z I).rank = 2 * I.card from
    oppositeIncidence_rank G hG z I hI, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at h
  apply Submodule.finrank_eq_zero.mp
  omega

theorem windowLabelCorrection_rank (I : Finset (Fin 7)) (hI : I.card = 5) :
    (windowLabelCorrection G hG z I).rank = 9 := by
  have hEnough : 3 ≤ I.card := by omega
  have hInj := windowIncidence_transpose_injective G hG z hEnough
  have hSurj := windowIncidence_surjective G hG z hEnough
  rw [windowLabelCorrection, windowLabelEquations, Matrix.rank, mulVecLin_mul, mulVecLin_mul,
    LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hSurj)]
  have h := (Submodule.equivMapOfInjective _ hInj (labelForm I).mulVecLin.range).finrank_eq
  exact h.symm.trans (labelForm_rank hI)

/-- The equations on the labels have the same nine-dimensional image
rank as the correction they induce on the window. -/
theorem windowLabelEquations_rank (I : Finset (Fin 7)) (hI : I.card = 5) :
    (windowLabelEquations G hG z I).rank = 9 := by
  apply le_antisymm
  · exact (rank_mul_le_left (labelForm I) (windowIncidence G hG z I)).trans (labelForm_rank hI).le
  · rw [← windowLabelCorrection_rank G hG z I hI]
    exact rank_mul_le_right _ _

/-- The label form doubles the difference between the two labels of
each fan pair. The constant term cancels in this difference. -/
theorem windowLabelEquations_mate_difference (I : Finset (Fin 7))
    (x : windowExterior G hG z I → K) (a : I × Bool) :
    (windowLabelEquations G hG z I *ᵥ x) a -
        (windowLabelEquations G hG z I *ᵥ x) (partner a) =
      2 * ((windowIncidence G hG z I *ᵥ x) a -
        (windowIncidence G hG z I *ᵥ x) (partner a)) := by
  rw [windowLabelEquations, ← mulVec_mulVec, labelForm_mulVec, labelForm_mulVec, partner_partner]
  ring

private theorem sum_incidence_mulVec (I : Finset (Fin 7)) (x : windowExterior G hG z I → K) :
    (∑ a, (windowIncidence G hG z I *ᵥ x) a) = 2 * ∑ w, x w := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, windowIncidence_column_sum, ← mul_sum]

/-- The label equations vanish exactly when every available label
has the prescribed multiple of the total coordinate sum. -/
theorem windowLabelEquations_mulVec_eq_zero_iff (I : Finset (Fin 7)) (hI : I.card = 5)
    (x : windowExterior G hG z I → K) :
    windowLabelEquations G hG z I *ᵥ x = 0 ↔
      ∀ a, (windowIncidence G hG z I *ᵥ x) a = 3 * ∑ w, x w := by
  rw [windowLabelEquations, ← mulVec_mulVec, labelForm_mulVec_eq_zero_iff hI]
  constructor
  · rintro ⟨c, hc⟩ a
    have hSum := sum_incidence_mulVec G hG z I x
    rw [hc] at hSum
    simp only [Function.const_apply, sum_const, card_univ, card_labels_of_five hI, nsmul_eq_mul] at hSum
    rw [hc]
    change c = 3 * ∑ w, x w
    rw [show ((10 : ℕ) : K) = 3 by decide] at hSum
    calc
      c = 5 * (3 * c) := by rw [← mul_assoc, show (5 : K) * 3 = 1 by decide, one_mul]
      _ = 5 * (2 * ∑ w, x w) := by rw [hSum]
      _ = 3 * ∑ w, x w := by rw [← mul_assoc, show (5 : K) * 2 = 3 by decide]
  · intro h
    exact ⟨3 * ∑ w, x w, funext h⟩

private theorem rank_paired_compression {P Q W : Type*} [Fintype P] [Fintype Q] [Fintype W]
    (M : Matrix P P K) (T : Matrix Q Q K) (hM : Mᵀ = M) (hT : Tᵀ = T)
    (X : Matrix P W K) (B : Matrix Q W K) :
    let H := Xᵀ * (M * X) + Bᵀ * (T * B)
    let C := fromRows (M * X) (T * B)
    H.rank + 2 * finrank K (C.mulVecLin.domRestrict H.mulVecLin.ker).range ≤ M.rank + T.rank := by
  dsimp only
  let A : Matrix (P ⊕ Q) (P ⊕ Q) K := fromBlocks M 0 0 T
  let U := fromRows X B
  have hSymm : Aᵀ = A := by simp [A, fromBlocks_transpose, hM, hT]
  have hC : A * U = fromRows (M * X) (T * B) := by
    simp [A, U, fromBlocks_mul_fromRows]
  have hH : Uᵀ * (fromRows (M * X) (T * B)) = Xᵀ * (M * X) + Bᵀ * (T * B) := by
    change (fromRows X B)ᵀ * (fromRows (M * X) (T * B)) = _
    rw [transpose_fromRows, fromCols_mul_fromRows]
  have h := symmetric_compression_rank_with_kernel_failures A hSymm U
  dsimp only at h
  rw [hC, hH, show A.rank = M.rank + T.rank from rank_block_diagonal _ _] at h
  exact h

/-- Exterior and label rows for extending vectors on a common window. -/
def windowExtensionEquations (I : Finset (Fin 7)) :
    Matrix (Outer G z ⊕ (I × Bool)) (↥(windowExterior G hG z I)) K :=
  fromRows ((exteriorSchur G z).submatrix id Subtype.val) (windowLabelEquations G hG z I)

/-- Independent failures of the exterior or label equations charge
two ranks beyond the corrected window rank and the five roots. -/
theorem windowExtension_rank_budget (I : Finset (Fin 7)) (hI : I.card = 5) :
    let H := windowMatrix G hG z I
    let C := windowExtensionEquations G hG z I
    5 + H.rank + 2 * finrank K (C.mulVecLin.domRestrict H.mulVecLin.ker).range ≤ (seidel G).rank := by
  classical
  dsimp only
  let O := Outer G z
  let W := windowExterior G hG z I
  let f : W → O := Subtype.val
  let M := exteriorSchur G z
  let B := windowIncidence G hG z I
  let X : Matrix O W K := (1 : Matrix O O K).submatrix id f
  have hX : M * X = M.submatrix id f := mul_coordinate_inclusion M f
  have hXT : Xᵀ * M.submatrix id f = exteriorSchurOn G z W W := by
    change ((1 : Matrix O O K).submatrix id f)ᵀ * M.submatrix id f = _
    rw [transpose_submatrix, transpose_one]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, exteriorSchurOn,
      submatrix_submatrix, Function.id_comp, Function.comp_id] using
      Matrix.one_submatrix_mul f (Equiv.refl O) (M.submatrix id f)
  have h := rank_paired_compression M (labelForm I) (exteriorSchur_transpose G z)
    (labelForm_transpose I) X B
  dsimp only at h
  rw [hX, hXT, labelForm_rank hI] at h
  change (exteriorSchurOn G z W W + windowLabelCorrection G hG z I).rank +
    2 * finrank K ((windowExtensionEquations G hG z I).mulVecLin.domRestrict
      (exteriorSchurOn G z W W + windowLabelCorrection G hG z I).mulVecLin.ker).range ≤ M.rank + 9 at h
  have hWindow := windowMatrix_eq_schur_add_correction G hG z I
  change windowMatrix G hG z I = exteriorSchurOn G z W W + windowLabelCorrection G hG z I at hWindow
  rw [← hWindow] at h
  have hExt := exteriorSchur_rank_add G z hG
  change M.rank + 14 = (seidel G).rank at hExt
  omega

/-- At most one unit of global slack makes the full exterior and
label constraints consequences of the local kernel equations. -/
theorem windowKernel_le_extensionKernel (I : Finset (Fin 7)) (hI : I.card = 5)
    (hRank : (seidel G).rank ≤ 6 + (windowMatrix G hG z I).rank) :
    (windowMatrix G hG z I).mulVecLin.ker ≤ (windowExtensionEquations G hG z I).mulVecLin.ker := by
  let H := windowMatrix G hG z I
  let C := windowExtensionEquations G hG z I
  let L := C.mulVecLin.domRestrict H.mulVecLin.ker
  have h := windowExtension_rank_budget G hG z I hI
  change 5 + H.rank + 2 * finrank K L.range ≤ (seidel G).rank at h
  change (seidel G).rank ≤ 6 + H.rank at hRank
  have hZero : finrank K L.range = 0 := by omega
  have hMap := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hZero)
  intro x hx
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hMap (⟨x, hx⟩ : H.mulVecLin.ker))

theorem windowKernel_eq_extensionKernel (I : Finset (Fin 7)) (hI : I.card = 5)
    (hRank : (seidel G).rank ≤ 6 + (windowMatrix G hG z I).rank) :
    (windowMatrix G hG z I).mulVecLin.ker = (windowExtensionEquations G hG z I).mulVecLin.ker := by
  apply le_antisymm (windowKernel_le_extensionKernel G hG z I hI hRank)
  intro x hx
  have h : windowExtensionEquations G hG z I *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  rw [windowExtensionEquations, fromRows_mulVec] at h
  have hLabel : windowLabelEquations G hG z I *ᵥ x = 0 :=
    funext fun a => congrFun h (Sum.inr a)
  have hRows : exteriorSchurOn G z (windowExterior G hG z I) (windowExterior G hG z I) *ᵥ x = 0 :=
    funext fun w => congrFun h (Sum.inl w.val)
  apply LinearMap.mem_ker.mpr
  change windowMatrix G hG z I *ᵥ x = 0
  rw [windowMatrix_eq_schur_add_correction, add_mulVec, hRows,
    windowLabelCorrection, ← mulVec_mulVec, hLabel, mulVec_zero, zero_add]

/-- A single label whose sum is incompatible with a local kernel
vector forces two ranks of extension beyond the five removed roots. -/
theorem seidel_rank_ge_of_window_label_mismatch (I : Finset (Fin 7)) (hI : I.card = 5)
    (x : windowExterior G hG z I → K) (hx : windowMatrix G hG z I *ᵥ x = 0)
    (a : I × Bool) (hMismatch : (windowIncidence G hG z I *ᵥ x) a ≠ 3 * ∑ w, x w) :
    7 + (windowMatrix G hG z I).rank ≤ (seidel G).rank := by
  by_contra! h
  have hRank : (seidel G).rank ≤ 6 + (windowMatrix G hG z I).rank := by omega
  have hKer := windowKernel_le_extensionKernel G hG z I hI hRank (LinearMap.mem_ker.mpr hx)
  have hExtend : windowExtensionEquations G hG z I *ᵥ x = 0 := LinearMap.mem_ker.mp hKer
  rw [windowExtensionEquations, fromRows_mulVec] at hExtend
  have hLabel : windowLabelEquations G hG z I *ᵥ x = 0 :=
    funext fun b => congrFun hExtend (Sum.inr b)
  exact hMismatch ((windowLabelEquations_mulVec_eq_zero_iff G hG z I hI x).mp hLabel a)

/-- The same inequality with only equations inside the window. The
right-hand side is the rank of its fan Schur block plus nine. -/
theorem window_local_rank_budget (I : Finset (Fin 7)) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let E := exteriorSchurOn G z W W
    let H := windowMatrix G hG z I
    let C := fromRows E (windowLabelEquations G hG z I)
    H.rank + 2 * finrank K (C.mulVecLin.domRestrict H.mulVecLin.ker).range ≤ E.rank + 9 := by
  classical
  intro W E
  dsimp only
  have hSymm : Eᵀ = E := by
    change (exteriorSchurOn G z W W)ᵀ = exteriorSchurOn G z W W
    rw [exteriorSchurOn, transpose_submatrix, exteriorSchur_transpose]
  have h := rank_paired_compression E (labelForm I) hSymm (labelForm_transpose I)
    (1 : Matrix W W K) (windowIncidence G hG z I)
  dsimp only at h
  rw [Matrix.mul_one, transpose_one, Matrix.one_mul, labelForm_rank hI] at h
  change (E + windowLabelCorrection G hG z I).rank +
    2 * finrank K ((fromRows E (windowLabelEquations G hG z I)).mulVecLin.domRestrict
      (E + windowLabelCorrection G hG z I).mulVecLin.ker).range ≤ E.rank + 9 at h
  rw [← windowMatrix_eq_schur_add_correction G hG z I] at h
  exact h

/-- Saturation of a window at global rank 36 splits its image into a
rank-22 Schur part and the independent rank-nine label part. -/
theorem windowSchur_rank_and_disjoint_at_31 (I : Finset (Fin 7)) (hI : I.card = 5)
    (hRank : (seidel G).rank ≤ 36) (hWindow : 31 ≤ (windowMatrix G hG z I).rank) :
    let W := windowExterior G hG z I
    let E := exteriorSchurOn G z W W
    let T := windowLabelCorrection G hG z I
    E.rank = 22 ∧ Disjoint E.mulVecLin.range T.mulVecLin.range ∧
      (windowMatrix G hG z I).mulVecLin.range = E.mulVecLin.range ⊔ T.mulVecLin.range := by
  intro W E T
  let H := windowMatrix G hG z I
  let C := fromRows E (windowLabelEquations G hG z I)
  have hLocal := window_local_rank_budget G hG z I hI
  change H.rank + 2 * finrank K (C.mulVecLin.domRestrict H.mulVecLin.ker).range ≤ E.rank + 9 at hLocal
  have hSub : E.rank ≤ (exteriorSchur G z).rank := rank_submatrix_le _ _ _
  have hExt := exteriorSchur_rank_add G z hG
  change 31 ≤ H.rank at hWindow
  have hE : E.rank = 22 := by omega
  have hT : T.rank = 9 := windowLabelCorrection_rank G hG z I hI
  have hRange : H.mulVecLin.range ≤ E.mulVecLin.range ⊔ T.mulVecLin.range := by
    have hSum : H = E + T := windowMatrix_eq_schur_add_correction G hG z I
    rw [hSum, mulVecLin_add]
    exact LinearMap.range_add_le _ _
  have hDimension := Submodule.finrank_mono hRange
  have hIntersection := Submodule.finrank_sup_add_finrank_inf_eq E.mulVecLin.range T.mulVecLin.range
  let R : Submodule K (W → K) := E.mulVecLin.range ⊔ T.mulVecLin.range
  let U : Submodule K (W → K) := E.mulVecLin.range ⊓ T.mulVecLin.range
  change H.rank ≤ finrank K R at hDimension
  change finrank K R + finrank K U = E.rank + T.rank at hIntersection
  have hZero : finrank K U = 0 := by omega
  have hEqual : H.mulVecLin.range = R := Submodule.eq_of_le_of_finrank_le hRange (by
    change finrank K R ≤ H.rank
    omega)
  exact ⟨hE, disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hZero), hEqual⟩

/-- Keep the same exterior vertex when passing to a larger set of labels. -/
def windowInclusion {I J : Finset (Fin 7)} (hJI : J ⊆ I) :
    windowExterior G hG z J → windowExterior G hG z I := fun w =>
  ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (hJI (groups_subset_of_mem_opposite G hG z J w.property ha)))⟩⟩

private theorem labelEquations_subwindow_eq_zero_iff {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) (hProper : ¬ I ⊆ J) (hI : I.card = 5)
    (x : windowExterior G hG z J → K) :
    (labelForm I * selectedFanIncidence G hG z I (windowExterior G hG z J)) *ᵥ x = 0 ↔
      selectedFanIncidence G hG z J (windowExterior G hG z J) *ᵥ x = 0 := by
  let S := windowExterior G hG z J
  let B := selectedFanIncidence G hG z I S
  let A := selectedFanIncidence G hG z J S
  have hAbsent (a : I × Bool) (ha : a.1.val ∉ J) : (B *ᵥ x) a = 0 := by
    change (∑ w, fanIncidence G z (selectedLabel G hG z I a) w.val * x w) = 0
    apply sum_eq_zero
    intro w _
    have hNot : selectedLabel G hG z I a ∉ labelsAt G z w.val.val := by
      intro he
      apply ha (groups_subset_of_mem_opposite G hG z J w.property (Finset.mem_image.mpr ⟨_, he, ?_⟩))
      exact fanGroup_coords G z hG a.1.val a.2
    rw [fanIncidence_entry, if_neg hNot, zero_mul]
  change (labelForm I * B) *ᵥ x = 0 ↔ A *ᵥ x = 0
  rw [← mulVec_mulVec, labelForm_mulVec_eq_zero_iff hI]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr hProper
    let u : I × Bool := (⟨a, (Finset.mem_sdiff.mp ha).1⟩, false)
    have hAt := hAbsent u (Finset.mem_sdiff.mp ha).2
    rw [hc] at hAt
    change c = 0 at hAt
    funext v
    let w : I × Bool := (⟨v.1.val, hJI v.1.property⟩, v.2)
    change (B *ᵥ x) w = 0
    rw [hc, hAt]
    rfl
  · intro h
    refine ⟨0, funext fun a => ?_⟩
    change (B *ᵥ x) a = 0
    by_cases ha : a.1.val ∈ J
    · exact congrFun h (⟨a.1.val, ha⟩, a.2)
    · exact hAbsent a ha

set_option maxHeartbeats 800000 in
/-- On a proper subwindow the extension kernel consists exactly of the
Schur column relations with zero label sums. -/
theorem windowExtension_subwindow_kernel_eq {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) (hProper : ¬ I ⊆ J) (hI : I.card = 5) :
    let S := windowExterior G hG z J
    ((windowExtensionEquations G hG z I).submatrix id (windowInclusion G hG z hJI)).mulVecLin.ker =
      ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker ⊓
        (selectedFanIncidence G hG z J S).mulVecLin.ker := by
  intro S
  have hC : (windowExtensionEquations G hG z I).submatrix id (windowInclusion G hG z hJI) =
      fromRows ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z))
        (labelForm I * selectedFanIncidence G hG z I S) := by
    ext u v
    cases u <;> rfl
  rw [hC]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, fromRows_mulVec]
  have hLabel := labelEquations_subwindow_eq_zero_iff G hG z hJI hProper hI x
  constructor
  · intro h
    exact ⟨funext fun w => congrFun h (Sum.inl w), hLabel.mp (funext fun a => congrFun h (Sum.inr a))⟩
  · rintro ⟨hSchur, hBal⟩
    funext u
    cases u with
    | inl w => exact congrFun hSchur w
    | inr a => exact congrFun (hLabel.mpr hBal) a

set_option maxHeartbeats 800000 in
/-- On any proper common exterior inside a nearly saturated window,
the local kernel is exactly the common Schur kernel with zero label sums. -/
theorem window_subwindow_kernel_eq {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) (hProper : ¬ I ⊆ J) (hI : I.card = 5)
    (hRank : (seidel G).rank ≤ 6 + (windowMatrix G hG z I).rank) :
    let S := windowExterior G hG z J
    ((windowMatrix G hG z I).submatrix id (windowInclusion G hG z hJI)).mulVecLin.ker =
      ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker ⊓
        (selectedFanIncidence G hG z J S).mulVecLin.ker := by
  classical
  dsimp only
  let f := windowInclusion G hG z hJI
  let H := windowMatrix G hG z I
  let C := windowExtensionEquations G hG z I
  have hH : H.mulVecLin.ker = C.mulVecLin.ker :=
    windowKernel_eq_extensionKernel G hG z I hI hRank
  have hKP : (H.submatrix id f).mulVecLin.ker = (C.submatrix id f).mulVecLin.ker := by
    rw [← mul_coordinate_inclusion H f, ← mul_coordinate_inclusion C f]
    simp only [Matrix.mulVecLin_mul, LinearMap.ker_comp, hH]
  exact hKP.trans (windowExtension_subwindow_kernel_eq G hG z hJI hProper hI)

/-- Two near-saturated windows impose the same equations on their
common exterior, with the same coordinates and label sums. -/
theorem two_windows_same_kernel_on_common_exterior {I₁ I₂ J : Finset (Fin 7)}
    (h₁ : J ⊆ I₁) (h₂ : J ⊆ I₂) (hp₁ : ¬ I₁ ⊆ J) (hp₂ : ¬ I₂ ⊆ J)
    (hI₁ : I₁.card = 5) (hI₂ : I₂.card = 5)
    (hr₁ : (seidel G).rank ≤ 6 + (windowMatrix G hG z I₁).rank)
    (hr₂ : (seidel G).rank ≤ 6 + (windowMatrix G hG z I₂).rank) :
    ((windowMatrix G hG z I₁).submatrix id (windowInclusion G hG z h₁)).mulVecLin.ker =
      ((windowMatrix G hG z I₂).submatrix id (windowInclusion G hG z h₂)).mulVecLin.ker :=
  (window_subwindow_kernel_eq G hG z h₁ hp₁ hI₁ hr₁).trans
    (window_subwindow_kernel_eq G hG z h₂ hp₂ hI₂ hr₂).symm

/-- When the adjacency differences on the core have rank 22 in the
rank-36 branch, the nearly saturated window kernel uses those differences
and the ordinary label balances on the common exterior. -/
theorem window_subwindow_kernel_eq_adjacency_differences {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) (hProper : ¬ I ⊆ J) (hI : I.card = 5)
    (hRank : (seidel G).rank ≤ 36) (hWindow : 30 ≤ (windowMatrix G hG z I).rank)
    (hDiff : 22 ≤ (FloodAsymmetryAdjacentRoots.fibreDifferenceExterior G z hG (univ \ J)).rank) :
    let S := windowExterior G hG z J
    ((windowMatrix G hG z I).submatrix id (windowInclusion G hG z hJI)).mulVecLin.ker =
      (FloodAsymmetryAdjacentRoots.fibreDifferenceExterior G z hG (univ \ J)).mulVecLin.ker ⊓
        (selectedFanIncidence G hG z J S).mulVecLin.ker := by
  dsimp only
  have h := window_subwindow_kernel_eq G hG z hJI hProper hI (by omega)
  dsimp only at h
  have hDiffKernel := FloodAsymmetryAdjacentRoots.fibreDifferenceExterior_kernel_eq_at_rank_limit
    G z hG (univ \ J) hRank hDiff
  dsimp only at hDiffKernel
  exact h.trans (congrArg (fun L => L ⊓ (selectedFanIncidence G hG z J
    (windowExterior G hG z J)).mulVecLin.ker) hDiffKernel.2.1.symm)

/-- The matrix used above is the existing corrected window for the
two omitted fan pairs, up to the indexing of the exterior vertices. -/
theorem windowMatrix_rank_twoFanTriangles (i j : Fin 7) (hij : i ≠ j) :
    (windowMatrix G hG z (univ \ {i, j})).rank =
      (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank := by
  let I : Finset (Fin 7) := univ \ {i, j}
  let W := windowExterior G hG z I
  let roots := twoFanTriangleRoots G hG z i j hij
  let extEmbedding : Outer G z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hMap : sharedExterior G roots = W.map extEmbedding := by
    rw [sharedExterior_twoFanTriangleRoots, triangleGroupExterior]
    change (disjointExterior G z hG {i, j}).map extEmbedding =
      (disjointExterior G z hG (univ \ I)).map extEmbedding
    have hI : univ \ I = ({i, j} : Finset (Fin 7)) :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
    rw [hI]
  let f (u : W) : ↥(sharedExterior G roots) :=
    ⟨u.val.val, hMap ▸ Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
  have hInj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : ↥(sharedExterior G roots) => w.val) h))
  have hSurj : Function.Surjective f := by
    intro u
    have h := Eq.mp (congrArg (fun R : Finset V => u.val ∈ R) hMap) u.property
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hMatrix : (exteriorMatrix G roots (-1)).submatrix e e = windowMatrix G hG z I := by
    ext u v
    have hEq : e u = e v ↔ u = v := e.injective.eq_iff
    have hVertex (v : W) : (e v).val = v.val.val := rfl
    simp only [exteriorMatrix, windowMatrix, submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, hEq, hVertex, of_apply]
  change (windowMatrix G hG z I).rank = (exteriorMatrix G roots (-1)).rank
  rw [← hMatrix, Matrix.rank_submatrix]

/-- A label mismatch in the full kernel of either original exterior
window of rank at least 30 excludes global Seidel rank 36. -/
theorem seidel_rank_ge_37_of_two_triangle_label_mismatch (i j : Fin 7) (hij : i ≠ j)
    (hWindow : 30 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank)
    (x : windowExterior G hG z (univ \ {i, j}) → K)
    (hx : windowMatrix G hG z (univ \ {i, j}) *ᵥ x = 0)
    (a : (↥((univ : Finset (Fin 7)) \ {i, j})) × Bool)
    (hMismatch : (windowIncidence G hG z (univ \ {i, j}) *ᵥ x) a ≠ 3 * ∑ w, x w) :
    37 ≤ (seidel G).rank := by
  let I : Finset (Fin 7) := univ \ {i, j}
  have hI : I.card = 5 := FloodAsymmetryWindowBalance.card_compl_fanPair hij
  have h := seidel_rank_ge_of_window_label_mismatch G hG z I hI x hx a hMismatch
  rw [windowMatrix_rank_twoFanTriangles G hG z i j hij] at h
  omega

end Graph

end

end FloodAsymmetryWindowBalance

end

section

/-!
# Balance from the three corrected windows

The original matrices on the common exteriors are restrictions of one
operator. Its fan incidence intertwines with four times the identity
plus the partner involution. This forces balance on their common kernel.
-/

namespace FloodAsymmetryBalancedWindows

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryWindowBalance
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem fromRows_mulVec_zero_iff {R T S : Type*} [Fintype S]
    (A : Matrix R S K) (C : Matrix T S K) (x : S → K) :
    fromRows A C *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ C *ᵥ x = 0 := by
  rw [fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun u => congrFun h (Sum.inl u), funext fun u => congrFun h (Sum.inr u)⟩
  · rintro ⟨hA, hC⟩
    funext u
    cases u with
    | inl v => exact congrFun hA v
    | inr v => exact congrFun hC v

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- The original corrected window equations on a selected column set. -/
def correctedExteriorOn (R S : Finset (Outer G z)) : Matrix R S K :=
  (correctedExterior G z).submatrix Subtype.val Subtype.val

private theorem fanIncidence_apply_eq_zero_of_support (y : Outer G z → K) (a : Fan G z)
    (hZero : ∀ w : Outer G z, fanGroup G z hG a ∈ labelGroups G z hG w → y w = 0) :
    (fanIncidence G z *ᵥ y) a = 0 := by
  change (∑ w, fanIncidence G z a w * y w) = 0
  apply Finset.sum_eq_zero
  intro w _
  rw [fanIncidence_entry]
  split_ifs with h
  · rw [hZero w (Finset.mem_image_of_mem _ h), mul_zero]
  · exact zero_mul _

theorem balanced_zeroExtend_iff (J : Finset (Fin 7)) (S : Finset (Outer G z))
    (hS : ∀ w ∈ S, labelGroups G z hG w ⊆ J) (x : S → K) :
    zeroExtend S x ∈ balancedExterior G z ↔ selectedFanIncidence G hG z J S *ᵥ x = 0 := by
  change fanIncidence G z *ᵥ zeroExtend S x = 0 ↔ selectedFanIncidence G hG z J S *ᵥ x = 0
  constructor
  · intro h
    rw [mulVec_zeroExtend] at h
    funext a
    exact congrFun h (selectedLabel G hG z J a)
  · intro h
    funext a
    by_cases ha : fanGroup G z hG a ∈ J
    · obtain ⟨⟨i, b⟩, rfl⟩ := (fanCoords G hG z).surjective a
      rw [fanGroup_coords] at ha
      have hRow := congrFun h (⟨i, ha⟩, b)
      rw [mulVec_zeroExtend]
      exact hRow
    · apply fanIncidence_apply_eq_zero_of_support G hG z
      intro w hw
      apply zeroExtend_apply_of_notMem
      intro hIn
      exact ha (hS w hIn hw)

/-- The full corrected column kernel agrees with the balanced Schur
kernel for any set of retained fan groups. -/
theorem correctedExterior_column_kernel_eq (J : Finset (Fin 7)) :
    let S := windowExterior G hG z J
    ((correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker =
      ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker ⊓
        (selectedFanIncidence G hG z J S).mulVecLin.ker := by
  intro S
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change ((correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)) *ᵥ x = 0 ↔
    ((exteriorSchur G z).submatrix id (Subtype.val : S → Outer G z)) *ᵥ x = 0 ∧
      selectedFanIncidence G hG z J S *ᵥ x = 0
  rw [← mulVec_zeroExtend (correctedExterior G z) S x, correctedExterior_mulVec_eq_zero_iff G z hG,
    mulVec_zeroExtend, balanced_zeroExtend_iff G hG z J S
      (fun w hw => groups_subset_of_mem_opposite G hG z J hw) x]
  exact and_comm

/-- Stack the three original forty-vertex exterior matrices on their
common columns. -/
def threeCorrectedWindows (i j k : Fin 7) :
    Matrix (↥(disjointExterior G z hG {i, j}) ⊕ ↥(disjointExterior G z hG {i, k}) ⊕
      ↥(disjointExterior G z hG {j, k})) (↥(disjointExterior G z hG {i, j, k})) K :=
  let S := disjointExterior G z hG {i, j, k}
  fromRows (correctedExteriorOn G z (disjointExterior G z hG {i, j}) S)
    (fromRows (correctedExteriorOn G z (disjointExterior G z hG {i, k}) S)
      (correctedExteriorOn G z (disjointExterior G z hG {j, k}) S))

private theorem threeCorrectedWindows_zero_of_balanced_iff (i j k : Fin 7)
    (x : disjointExterior G z hG {i, j, k} → K)
    (hx : zeroExtend (disjointExterior G z hG {i, j, k}) x ∈ balancedExterior G z) :
    threeCorrectedWindows G hG z i j k *ᵥ x = 0 ↔ x ∈ threeWindowKernel G hG z i j k := by
  let S := disjointExterior G z hG {i, j, k}
  have h := correctedExterior_mulVec_of_balanced G z hG (zeroExtend S x) hx
  rw [mulVec_zeroExtend, mulVec_zeroExtend] at h
  have hRow (W : Finset (Outer G z)) :
      correctedExteriorOn G z W S *ᵥ x = exteriorSchurOn G z W S *ᵥ x :=
    funext fun w => congrFun h w.val
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  change fromRows (correctedExteriorOn G z W₁ S)
      (fromRows (correctedExteriorOn G z W₂ S) (correctedExteriorOn G z W₃ S)) *ᵥ x = 0 ↔
    x ∈ threeWindowKernel G hG z i j k
  rw [fromRows_mulVec_zero_iff, fromRows_mulVec_zero_iff, hRow W₁, hRow W₂, hRow W₃]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨LinearMap.mem_ker.mpr h₁, LinearMap.mem_ker.mpr h₂⟩, LinearMap.mem_ker.mpr h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨LinearMap.mem_ker.mp h₁, LinearMap.mem_ker.mp h₂, LinearMap.mem_ker.mp h₃⟩

/-- The original three windows force all label balances on their
common support, with no lower bound on their ranks. -/
theorem threeCorrectedWindows_kernel_balanced (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : disjointExterior G z hG {i, j, k} → K)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ x = 0) :
    zeroExtend (disjointExterior G z hG {i, j, k}) x ∈ balancedExterior G z := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (univ \ I)
  let w := zeroExtend S x
  let y := correctedExterior G z *ᵥ w
  let B := fanIncidence G z
  let p := (fanPairing G hG z).partner
  have hRows (W : Finset (Outer G z)) (v : W) (hW : correctedExteriorOn G z W S *ᵥ x = 0) :
      y v.val = 0 := by
    change (correctedExterior G z *ᵥ zeroExtend S x) v.val = 0
    rw [mulVec_zeroExtend]
    exact congrFun hW v
  simp only [threeCorrectedWindows, fromRows_mulVec_zero_iff] at hx
  have hSupport (v : Outer G z) (hv : v ∉ Q) : y v = 0 := by
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk v with (h₁ | h₂ | h₃) | hQ
    · exact hRows _ ⟨v, h₁⟩ hx.1
    · exact hRows _ ⟨v, h₂⟩ hx.2.1
    · exact hRows _ ⟨v, h₃⟩ hx.2.2
    · exact False.elim (hv hQ)
  have hInput (a : Fan G z) (ha : fanGroup G z hG a ∈ I) : (B *ᵥ w) a = 0 := by
    apply fanIncidence_apply_eq_zero_of_support G hG z
    intro v hv
    apply zeroExtend_apply_of_notMem
    exact fun he => Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hv ha
  have hOutput (a : Fan G z) (ha : fanGroup G z hG a ∉ I) : (B *ᵥ y) a = 0 := by
    apply fanIncidence_apply_eq_zero_of_support G hG z
    intro v hv
    exact hSupport v (fun he => ha (groups_subset_of_mem_opposite G hG z I he hv))
  have hFan (a : Fan G z) (ha : fanGroup G z hG a ∉ I) :
      4 * (B *ᵥ w) a + (B *ᵥ w) (p a) = 0 := by
    have h := fanIncidence_correctedExterior_apply G z hG w a
    change (B *ᵥ y) a = _ at h
    exact h.symm.trans (hOutput a ha)
  apply LinearMap.mem_ker.mpr
  change B *ᵥ w = 0
  funext a
  change (B *ᵥ w) a = 0
  by_cases ha : fanGroup G z hG a ∈ I
  · exact hInput a ha
  · have hp : fanGroup G z hG (p a) ∉ I := by simpa [p] using ha
    have hPair := hFan (p a) hp
    have hpp : p (p a) = a := (fanPairing G hG z).involutive a
    rw [hpp] at hPair
    have h : (15 : K) * (B *ᵥ w) a = 0 := by linear_combination 4 * hFan a ha - hPair
    simpa only [show (15 : K) = 1 by decide, one_mul] using h

/-- The label balances are redundant in the intersection of the three
original kernels. Their common kernel is the balanced Schur window kernel. -/
theorem threeCorrectedWindows_kernel_eq (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    (threeCorrectedWindows G hG z i j k).mulVecLin.ker =
      threeWindowKernel G hG z i j k ⊓
        (selectedFanIncidence G hG z (univ \ I) S).mulVecLin.ker := by
  intro I S
  ext x
  change threeCorrectedWindows G hG z i j k *ᵥ x = 0 ↔
      x ∈ threeWindowKernel G hG z i j k ⊓
        (selectedFanIncidence G hG z (univ \ I) S).mulVecLin.ker
  have hBal : zeroExtend S x ∈ balancedExterior G z ↔
      selectedFanIncidence G hG z (univ \ I) S *ᵥ x = 0 := by
    apply balanced_zeroExtend_iff G hG z
    intro w hw a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (mem_filter.mp hw).2 ha⟩
  constructor
  · intro h
    have hx := threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x h
    exact ⟨(threeCorrectedWindows_zero_of_balanced_iff G hG z i j k x hx).mp h,
      LinearMap.mem_ker.mpr (hBal.mp hx)⟩
  · rintro ⟨hRows, hInc⟩
    have hx := hBal.mpr (LinearMap.mem_ker.mp hInc)
    exact (threeCorrectedWindows_zero_of_balanced_iff G hG z i j k x hx).mpr hRows

/-- The uncorrected adjacency on the remaining rows, from the opposite
vertices to the common support. -/
def oppositeAdjacency (I : Finset (Fin 7)) :
    Matrix (↥(disjointExterior G z hG (univ \ I))) (↥(disjointExterior G z hG I)) K :=
  (G.adjMatrix K).submatrix (fun u => u.val.val) (fun v => v.val.val)

theorem correctedOpposite_mulVec_of_balanced (I : Finset (Fin 7))
    (x : disjointExterior G z hG I → K)
    (hx : zeroExtend (disjointExterior G z hG I) x ∈ balancedExterior G z) :
    correctedExteriorOn G z (disjointExterior G z hG (univ \ I))
        (disjointExterior G z hG I) *ᵥ x = -(oppositeAdjacency G hG z I *ᵥ x) := by
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (univ \ I)
  have hSum := sum_eq_zero_of_balanced G z hG (zeroExtend S x) hx
  rw [sum_zeroExtend] at hSum
  have hSchur := correctedExterior_mulVec_of_balanced G z hG (zeroExtend S x) hx
  rw [mulVec_zeroExtend, mulVec_zeroExtend] at hSchur
  have hRows : correctedExteriorOn G z Q S *ᵥ x = exteriorSchurOn G z Q S *ᵥ x :=
    funext fun q => congrFun hSchur q.val
  rw [hRows, exteriorSchurOn_opposite]
  funext q
  change (∑ w : S, (2 - G.adjMatrix K q.val.val w.val.val) * x w) =
    -(∑ w : S, G.adjMatrix K q.val.val w.val.val * x w)
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hSum, mul_zero, zero_sub]

/-- Three original windows and the opposite adjacency recover exactly
the full corrected column kernel. -/
theorem threeCorrectedWindows_and_opposite_kernel_eq (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    ((correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)).mulVecLin.ker =
      (threeCorrectedWindows G hG z i j k).mulVecLin.ker ⊓ (oppositeAdjacency G hG z I).mulVecLin.ker := by
  intro I S
  let Q := disjointExterior G z hG (univ \ I)
  let C := (correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, threeCorrectedWindows,
    fromRows_mulVec_zero_iff]
  change C *ᵥ x = 0 ↔ (_ ∧ _ ∧ _) ∧ oppositeAdjacency G hG z I *ᵥ x = 0
  constructor
  · intro h
    have hRow (W : Finset (Outer G z)) : correctedExteriorOn G z W S *ᵥ x = 0 :=
      funext fun w => congrFun h w.val
    have hBal : zeroExtend S x ∈ balancedExterior G z := by
      have hZero := (mulVec_zeroExtend (correctedExterior G z) S x).trans h
      exact ((correctedExterior_mulVec_eq_zero_iff G z hG _).mp hZero).1
    have hOpp := hRow Q
    rw [correctedOpposite_mulVec_of_balanced G hG z I x hBal, neg_eq_zero] at hOpp
    exact ⟨⟨hRow _, hRow _, hRow _⟩, hOpp⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, hOpp⟩
    have hStack : threeCorrectedWindows G hG z i j k *ᵥ x = 0 := by
      simp only [threeCorrectedWindows, fromRows_mulVec_zero_iff]
      exact ⟨h₁, h₂, h₃⟩
    have hBal := threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x hStack
    have hQ : correctedExteriorOn G z Q S *ᵥ x = 0 := by
      rw [correctedOpposite_mulVec_of_balanced G hG z I x hBal, hOpp, neg_zero]
    funext w
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk w with (h₁' | h₂' | h₃') | hQ'
    · exact congrFun h₁ ⟨w, h₁'⟩
    · exact congrFun h₂ ⟨w, h₂'⟩
    · exact congrFun h₃ ⟨w, h₃'⟩
    · exact congrFun hQ ⟨w, hQ'⟩

theorem rank_add_restricted_range_eq {R T U S : Type*} [Fintype S]
    (A : Matrix R S K) (B : Matrix T S K) (C : Matrix U S K)
    (hK : C.mulVecLin.ker = A.mulVecLin.ker ⊓ B.mulVecLin.ker) :
    A.rank + finrank K (B.mulVecLin.domRestrict A.mulVecLin.ker).range = C.rank := by
  let Q := A.mulVecLin.ker
  let L := B.mulVecLin.domRestrict Q
  have hLe : C.mulVecLin.ker ≤ Q := by
    rw [hK]
    exact inf_le_left
  have hKer : L.ker = C.mulVecLin.ker.comap Q.subtype := by
    ext x
    have hx : A.mulVecLin x.val = 0 := LinearMap.mem_ker.mp x.property
    change B.mulVecLin x.val = 0 ↔ x.val ∈ C.mulVecLin.ker
    simp only [hK, Submodule.mem_inf, LinearMap.mem_ker, hx, true_and]
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hC := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hL := LinearMap.finrank_range_add_finrank_ker L
  rw [hKer, (Submodule.comapSubtypeEquivOfLe hLe).finrank_eq] at hL
  change A.rank + finrank K Q = finrank K (S → K) at hA
  change C.rank + finrank K C.mulVecLin.ker = finrank K (S → K) at hC
  change finrank K L.range + finrank K C.mulVecLin.ker = finrank K Q at hL
  change A.rank + finrank K L.range = C.rank
  omega

/-- The opposite adjacency adds exactly the independent equations
that are missing from the three corrected windows. -/
theorem threeCorrectedWindows_rank_add_opposite (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let C := threeCorrectedWindows G hG z i j k
    C.rank + finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range =
      ((correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)).rank :=
  rank_add_restricted_range_eq _ _ _ (threeCorrectedWindows_and_opposite_kernel_eq G hG z i j k hij hik hjk)

theorem windowMatrix_eq_correctedExteriorOn (I : Finset (Fin 7)) :
    let W := windowExterior G hG z I
    windowMatrix G hG z I = correctedExteriorOn G z W W := by
  dsimp only
  ext u v
  have hEq : u.val = v.val ↔ u = v := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [windowMatrix, correctedExteriorOn, Matrix.submatrix_apply, correctedExterior_entry,
    Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, of_apply,
    hEq, sub_eq_add_neg]

private theorem windowMatrix_submatrix_eq_correctedExteriorOn {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) :
    (windowMatrix G hG z I).submatrix id (windowInclusion G hG z hJI) =
      correctedExteriorOn G z (windowExterior G hG z I) (windowExterior G hG z J) := by
  simp only [windowMatrix_eq_correctedExteriorOn G hG z I, correctedExteriorOn, submatrix_submatrix,
    Function.comp_id]
  rfl

private theorem rank_eq_of_matrix_ker_eq {R T S : Type*} [Fintype S]
    (A : Matrix R S K) (C : Matrix T S K) (h : A.mulVecLin.ker = C.mulVecLin.ker) :
    A.rank = C.rank := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hC := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [← Matrix.rank, h] at hA
  rw [← Matrix.rank] at hC
  exact Nat.add_right_cancel (hA.trans hC.symm)

set_option maxHeartbeats 800000 in
/-- On a proper common support every new independent equation of the
full exterior costs two ranks beyond the window rank and its roots. -/
theorem window_subwindow_rank_budget {I J : Finset (Fin 7)}
    (hJI : J ⊆ I) (hProper : ¬ I ⊆ J) (hI : I.card = 5) :
    let W := windowExterior G hG z I
    let S := windowExterior G hG z J
    let D := correctedExterior G z
    5 + (windowMatrix G hG z I).rank +
      2 * ((D.submatrix id (Subtype.val : S → Outer G z)).rank -
        (correctedExteriorOn G z W S).rank) ≤ (seidel G).rank := by
  classical
  intro W S
  dsimp only
  let f : S → W := windowInclusion G hG z hJI
  let P : Matrix W S K := (1 : Matrix W W K).submatrix id f
  let H := windowMatrix G hG z I
  let C := windowExtensionEquations G hG z I
  let E := C.submatrix id f
  let A := correctedExteriorOn G z W S
  let D := (correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)
  let L := C.mulVecLin.domRestrict H.mulVecLin.ker
  let N := E.mulVecLin.domRestrict A.mulVecLin.ker
  have hHP : H * P = A := calc
    _ = H.submatrix id f := by
      simpa only [P, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        Matrix.mul_submatrix_one (Equiv.refl W) f H
    _ = A := windowMatrix_submatrix_eq_correctedExteriorOn G hG z hJI
  have hCP : C * P = E := by
    simpa only [P, E, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.mul_submatrix_one (Equiv.refl W) f C
  have hKer := (windowExtension_subwindow_kernel_eq G hG z hJI hProper hI).trans
    (correctedExterior_column_kernel_eq G hG z J).symm
  change E.mulVecLin.ker = D.mulVecLin.ker at hKer
  have hDE : E.rank = D.rank := rank_eq_of_matrix_ker_eq E D hKer
  have hInc : E.mulVecLin.ker ≤ A.mulVecLin.ker := by
    rw [hKer]
    intro x hx
    apply LinearMap.mem_ker.mpr
    have hZero : D *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    funext w
    exact congrFun hZero w.val
  have hDim : A.rank + finrank K N.range = D.rank := by
    have hInf : E.mulVecLin.ker = A.mulVecLin.ker ⊓ E.mulVecLin.ker :=
      (inf_eq_right.mpr hInc).symm
    exact (rank_add_restricted_range_eq A E E hInf).trans hDE
  have hRange : N.range ≤ L.range := by
    rintro _ ⟨x, rfl⟩
    have hx : A *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    have hPx : P *ᵥ x.val ∈ H.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      change H *ᵥ (P *ᵥ x.val) = 0
      rw [mulVec_mulVec, hHP, hx]
    refine ⟨⟨P *ᵥ x.val, hPx⟩, ?_⟩
    change C *ᵥ (P *ᵥ x.val) = E *ᵥ x.val
    rw [mulVec_mulVec, hCP]
  have hLe := Submodule.finrank_mono hRange
  have hBudget := windowExtension_rank_budget G hG z I hI
  change 5 + H.rank + 2 * finrank K L.range ≤ (seidel G).rank at hBudget
  change 5 + H.rank + 2 * (D.rank - A.rank) ≤ (seidel G).rank
  omega

/-- The uncorrected opposite rows can add at most two independent
equations to the common kernel of the original three windows. -/
theorem threeCorrectedWindows_opposite_rank_le_two (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let C := threeCorrectedWindows G hG z i j k
    finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range ≤ 2 := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := disjointExterior G z hG (univ \ I)
  let C := threeCorrectedWindows G hG z i j k
  let N := C.mulVecLin.ker
  let A := (oppositeAdjacency G hG z I).mulVecLin.domRestrict N
  let R := oppositeResidual G hG z i j k
  have hInc : N ≤ threeWindowKernel G hG z i j k := by
    change C.mulVecLin.ker ≤ _
    rw [threeCorrectedWindows_kernel_eq G hG z i j k hij hik hjk]
    exact inf_le_left
  have hRange : A.range ≤ (-R).range := by
    rintro _ ⟨x, rfl⟩
    have hx : C *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    have hBal := threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x.val hx
    have h := correctedExterior_mulVec_of_balanced G z hG (zeroExtend S x.val) hBal
    rw [mulVec_zeroExtend, mulVec_zeroExtend] at h
    have hQ : correctedExteriorOn G z Q S *ᵥ x.val = exteriorSchurOn G z Q S *ᵥ x.val :=
      funext fun q => congrFun h q.val
    refine ⟨⟨x.val, hInc x.property⟩, ?_⟩
    change -(exteriorSchurOn G z Q S *ᵥ x.val) = oppositeAdjacency G hG z I *ᵥ x.val
    rw [← hQ, correctedOpposite_mulVec_of_balanced G hG z I x.val hBal, neg_neg]
  rw [LinearMap.range_neg] at hRange
  exact (Submodule.finrank_mono hRange).trans
    (three_triangle_oppositeResidual_rank_le_two G hG z i j k hij hik hjk)

set_option maxHeartbeats 800000 in
/-- A rank budget written entirely in terms of the original three
windows and their opposite adjacency. It covers unsaturated windows. -/
theorem threeCorrectedWindows_rank_budget (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let W := disjointExterior G z hG {i, j}
    let C := threeCorrectedWindows G hG z i j k
    let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    5 + t + 2 * (C.rank - (correctedExteriorOn G z W S).rank + q) ≤ (seidel G).rank := by
  intro I S W C
  dsimp only
  let D := (correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)
  let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
  let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
  let I' : Finset (Fin 7) := univ \ {i, j}
  let J : Finset (Fin 7) := univ \ I
  have hJI : J ⊆ I' := by
    intro a ha
    simp only [J, I, I', mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hProper : ¬ I' ⊆ J := by
    intro h
    have hk : k ∈ I' := by simp [I', hik.symm, hjk.symm]
    have hOut := h hk
    simp [J, I] at hOut
  have hI' : I'.card = 5 := FloodAsymmetryWindowBalance.card_compl_fanPair hij
  have hBudget := window_subwindow_rank_budget G hG z hJI hProper hI'
  dsimp only at hBudget
  have hW : windowExterior G hG z I' = W :=
    congrArg (disjointExterior G z hG)
      (Finset.sdiff_sdiff_eq_self (Finset.subset_univ ({i, j} : Finset (Fin 7))))
  have hS : windowExterior G hG z J = S :=
    congrArg (disjointExterior G z hG) (Finset.sdiff_sdiff_eq_self (Finset.subset_univ I))
  have ht : (windowMatrix G hG z I').rank = t :=
    windowMatrix_rank_twoFanTriangles G hG z i j hij
  rw [ht, hW, hS] at hBudget
  change 5 + t + 2 * (D.rank - (correctedExteriorOn G z W S).rank) ≤ (seidel G).rank at hBudget
  have hOpp := threeCorrectedWindows_rank_add_opposite G hG z i j k hij hik hjk
  change C.rank + q = D.rank at hOpp
  have hFirst : (correctedExteriorOn G z W S).rank ≤ C.rank :=
    rank_submatrix_le C Sum.inl id
  change 5 + t + 2 * (C.rank - (correctedExteriorOn G z W S).rank + q) ≤ (seidel G).rank
  omega

/-- Even a window of rank 28 or 29 excludes global rank 36 when the
opposite rows add two independent conditions on the corrected common kernel. -/
theorem seidel_rank_ge_37_of_two_corrected_opposite_conditions (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hWindow : 28 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank)
    (hOpp : 2 ≤ finrank K ((oppositeAdjacency G hG z {i, j, k}).mulVecLin.domRestrict
      (threeCorrectedWindows G hG z i j k).mulVecLin.ker).range) :
    37 ≤ (seidel G).rank := by
  have h := threeCorrectedWindows_rank_budget G hG z i j k hij hik hjk
  dsimp only at h
  omega

end

end FloodAsymmetryBalancedWindows

end

section

/-!
# Comparing two corrected windows on their common columns

The common-neighbor equation fixes the Gram matrix of the unseen rows.
After the two windows and the label equations vanish, the remaining
sixteen rows of the third window are detected by eight paired differences.
-/

namespace FloodAsymmetryTwoWindows

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryBalancedWindows
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

private theorem correctedExteriorOn_transpose (R S : Finset (Outer G z)) :
    (correctedExteriorOn G z R S)ᵀ = correctedExteriorOn G z S R := by
  simp only [correctedExteriorOn, transpose_submatrix, correctedExterior_transpose]

private theorem correctedExteriorOn_product_apply (R S : Finset (Outer G z)) (u v : S) :
    (correctedExteriorOn G z S R * correctedExteriorOn G z R S) u v =
      ∑ w ∈ R, correctedExterior G z u.val w * correctedExterior G z w v.val := by
  rw [Matrix.mul_apply, ← Finset.sum_coe_sort R
    (fun w => correctedExterior G z u.val w * correctedExterior G z w v.val)]
  rfl

theorem two_corrected_windows_intersection (i j k : Fin 7) :
    disjointExterior G z hG {i, j} ∩ disjointExterior G z hG {i, k} =
      disjointExterior G z hG {i, j, k} := by
  rw [← disjointExterior_union_eq G hG z]
  congr 1
  ext a
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

private theorem sum_two_windows_remaining (i j k : Fin 7) (f : Outer G z → K) :
    let S := disjointExterior G z hG {i, j, k}
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
    (∑ w ∈ W₁, f w) + (∑ w ∈ W₂, f w) + (∑ w ∈ R, f w) =
      (∑ w, f w) + ∑ w ∈ S, f w := by
  dsimp only
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  have hPair := Finset.sum_union_inter (s₁ := W₁) (s₂ := W₂) (f := f)
  have hRest := Finset.sum_sdiff (f := f) (Finset.subset_univ (W₁ ∪ W₂))
  rw [show W₁ ∩ W₂ = _ from two_corrected_windows_intersection G hG z i j k] at hPair
  linear_combination -hPair + hRest

/-- The Gram matrix of the rows missed by two windows is determined by
the two windows, their common block, and the common label incidence. -/
theorem two_corrected_windows_product_identity (i j k : Fin 7) :
    let S := disjointExterior G z hG {i, j, k}
    let W₁ := disjointExterior G z hG {i, j}
    let W₂ := disjointExterior G z hG {i, k}
    let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
    let C₁ := correctedExteriorOn G z W₁ S
    let C₂ := correctedExteriorOn G z W₂ S
    let E := correctedExteriorOn G z R S
    let A := correctedExteriorOn G z S S
    let B := (fanIncidence G z).submatrix id (Subtype.val : S → Outer G z)
    C₁ᵀ * C₁ + C₂ᵀ * C₂ + Eᵀ * E = A * A - Bᵀ * B - of (fun _ _ => 1) := by
  dsimp only
  simp only [correctedExteriorOn_transpose]
  ext u v
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
  let D := correctedExterior G z
  let B := (fanIncidence G z).submatrix id (Subtype.val : S → Outer G z)
  let f (w : Outer G z) := D u.val w * D w v.val
  have hSum := sum_two_windows_remaining G hG z i j k f
  dsimp only at hSum
  have hAll : (∑ w, f w) = -(Bᵀ * B) u v - 1 := by
    change (D * D) u.val v.val = _
    rw [show D * D = -((fanIncidence G z)ᵀ * fanIncidence G z) - of (fun _ _ => 1)
      from correctedExterior_mul_self G z hG]
    rfl
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, correctedExteriorOn_product_apply]
  change (∑ w ∈ W₁, f w) + (∑ w ∈ W₂, f w) + (∑ w ∈ R, f w) =
    (∑ w ∈ S, f w) - (Bᵀ * B) u v - 1
  linear_combination hSum + hAll

theorem card_two_windows_remaining (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((univ : Finset (Outer G z)) \
      (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k})).card = 28 := by
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  have h₁ : W₁.card = 40 := card_disjointExterior G z hG (Finset.card_pair hij)
  have h₂ : W₂.card = 40 := card_disjointExterior G z hG (Finset.card_pair hik)
  have hInter : (W₁ ∩ W₂).card = 24 := by
    change (disjointExterior G z hG {i, j} ∩ disjointExterior G z hG {i, k}).card = 24
    rw [two_corrected_windows_intersection G hG z, card_disjointExterior_eq G z hG,
      card_group_triple i j k hij hik hjk]
    decide
  have hUnion := Finset.card_union_add_card_inter W₁ W₂
  have hCard : (W₁ ∪ W₂).card = 56 := by omega
  change ((univ : Finset (Outer G z)) \ (W₁ ∪ W₂)).card = 28
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
    exterior_card G z hG, hCard]

/-- Label sums on the remaining rows, as predicted by the two visible
windows and their common block. -/
def twoWindowRemainingIncidence (i j k : Fin 7) :
    Matrix (Fan G z) (↥(disjointExterior G z hG {i, j, k})) K :=
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let B (U : Finset (Outer G z)) : Matrix (Fan G z) U K :=
    (fanIncidence G z).submatrix id Subtype.val
  let P : Matrix (Fan G z) S K := of fun a w =>
    4 * fanIncidence G z a w.val + fanIncidence G z ((fanPairing G hG z).partner a) w.val
  P + B S * correctedExteriorOn G z S S -
    B W₁ * correctedExteriorOn G z W₁ S - B W₂ * correctedExteriorOn G z W₂ S

theorem twoWindowRemainingIncidence_eq (i j k : Fin 7) :
    let S := disjointExterior G z hG {i, j, k}
    let R := (univ : Finset (Outer G z)) \
      (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k})
    twoWindowRemainingIncidence G hG z i j k =
      (fanIncidence G z).submatrix id (Subtype.val : R → Outer G z) * correctedExteriorOn G z R S := by
  dsimp only
  ext a w
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
  let f (v : Outer G z) := fanIncidence G z a v * correctedExterior G z v w.val
  let e := 4 * fanIncidence G z a w.val + fanIncidence G z ((fanPairing G hG z).partner a) w.val
  have hSum := sum_two_windows_remaining G hG z i j k f
  have hAll : (∑ v, f v) = e := fanIncidence_correctedExterior_entry G z hG a w.val
  have hProduct (U : Finset (Outer G z)) :
      ((fanIncidence G z).submatrix id (Subtype.val : U → Outer G z) *
        correctedExteriorOn G z U S) a w = ∑ v ∈ U, f v := by
    rw [Matrix.mul_apply, ← Finset.sum_coe_sort U f]
    rfl
  change e +
    ((fanIncidence G z).submatrix id (Subtype.val : S → Outer G z) * correctedExteriorOn G z S S) a w -
    ((fanIncidence G z).submatrix id (Subtype.val : W₁ → Outer G z) * correctedExteriorOn G z W₁ S) a w -
    ((fanIncidence G z).submatrix id (Subtype.val : W₂ → Outer G z) * correctedExteriorOn G z W₂ S) a w =
    ((fanIncidence G z).submatrix id (Subtype.val : R → Outer G z) * correctedExteriorOn G z R S) a w
  rw [hProduct S, hProduct W₁, hProduct W₂, hProduct R]
  dsimp only at hSum
  linear_combination -hSum - hAll

/-- The Gram matrix of the label and graph columns on the remaining
rows, computed using just the first two windows. -/
def twoWindowRemainingGram (i j k : Fin 7) :
    Matrix (Fan G z ⊕ ↥(disjointExterior G z hG {i, j, k}))
      (Fan G z ⊕ ↥(disjointExterior G z hG {i, j, k})) K :=
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
  let B := (fanIncidence G z).submatrix id (Subtype.val : S → Outer G z)
  let Bᵣ := (fanIncidence G z).submatrix id (Subtype.val : R → Outer G z)
  let A := correctedExteriorOn G z S S
  let C₁ := correctedExteriorOn G z W₁ S
  let C₂ := correctedExteriorOn G z W₂ S
  let T := twoWindowRemainingIncidence G hG z i j k
  fromBlocks (Bᵣ * Bᵣᵀ) T Tᵀ
    (A * A - Bᵀ * B - of (fun _ _ => 1) - C₁ᵀ * C₁ - C₂ᵀ * C₂)

/-- The predicted matrix is the Gram of the omitted rows for any completion. -/
theorem twoWindowRemainingGram_factorization (i j k : Fin 7) :
    let S := disjointExterior G z hG {i, j, k}
    let R := (univ : Finset (Outer G z)) \
      (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k})
    let X := fromCols ((fanIncidence G z).submatrix id (Subtype.val : R → Outer G z))ᵀ
      (correctedExteriorOn G z R S)
    twoWindowRemainingGram G hG z i j k = Xᵀ * X := by
  dsimp only
  let S := disjointExterior G z hG {i, j, k}
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let R := (univ : Finset (Outer G z)) \ (W₁ ∪ W₂)
  let B := (fanIncidence G z).submatrix id (Subtype.val : S → Outer G z)
  let Bᵣ := (fanIncidence G z).submatrix id (Subtype.val : R → Outer G z)
  let C₁ := correctedExteriorOn G z W₁ S
  let C₂ := correctedExteriorOn G z W₂ S
  let E := correctedExteriorOn G z R S
  let A := correctedExteriorOn G z S S
  let T := twoWindowRemainingIncidence G hG z i j k
  have hInc : T = Bᵣ * E := twoWindowRemainingIncidence_eq G hG z i j k
  have hBottom : Eᵀ * E = A * A - Bᵀ * B - of (fun _ _ => 1) - C₁ᵀ * C₁ - C₂ᵀ * C₂ := by
    have h := two_corrected_windows_product_identity G hG z i j k
    change C₁ᵀ * C₁ + C₂ᵀ * C₂ + Eᵀ * E = A * A - Bᵀ * B - of (fun _ _ => 1) at h
    rw [← h]
    abel
  change fromBlocks (Bᵣ * Bᵣᵀ) T Tᵀ
    (A * A - Bᵀ * B - of (fun _ _ => 1) - C₁ᵀ * C₁ - C₂ᵀ * C₂) = (fromCols Bᵣᵀ E)ᵀ * fromCols Bᵣᵀ E
  rw [hInc, ← hBottom, transpose_fromCols, transpose_transpose, fromRows_mul_fromCols,
    transpose_mul]

/-- A condition on the two visible windows alone. Their predicted
augmented Gram matrix has at most the twenty-eight remaining ranks. -/
theorem twoWindowRemainingGram_rank_le (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (twoWindowRemainingGram G hG z i j k).rank ≤ 28 := by
  let R := (univ : Finset (Outer G z)) \
    (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k})
  let X := fromCols ((fanIncidence G z).submatrix id (Subtype.val : R → Outer G z))ᵀ
    (correctedExteriorOn G z R (disjointExterior G z hG {i, j, k}))
  have hGram : twoWindowRemainingGram G hG z i j k = Xᵀ * X :=
    twoWindowRemainingGram_factorization G hG z i j k
  rw [hGram]
  have hCard := card_two_windows_remaining G hG z i j k hij hik hjk
  have hX := rank_le_card_height X
  rw [Fintype.card_coe, hCard] at hX
  exact (rank_mul_le_right _ _).trans hX

/-- The first two windows stacked on their common columns. -/
def twoCorrectedWindows (i j k : Fin 7) :
    Matrix (↥(disjointExterior G z hG {i, j}) ⊕ ↥(disjointExterior G z hG {i, k}))
      (↥(disjointExterior G z hG {i, j, k})) K :=
  let S := disjointExterior G z hG {i, j, k}
  fromRows (correctedExteriorOn G z (disjointExterior G z hG {i, j}) S)
    (correctedExteriorOn G z (disjointExterior G z hG {i, k}) S)

/-- Labels in groups outside all three chosen triangles. -/
abbrev CommonLabels (i j k : Fin 7) := (↥((univ : Finset (Fin 7)) \ {i, j, k})) × Bool

theorem card_commonLabels (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fintype.card (CommonLabels i j k) = 8 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_group_triple i j k hij hik hjk]

theorem commonLabel_ne (i j k : Fin 7) (a : CommonLabels i j k) :
    a.1.val ≠ i ∧ a.1.val ≠ j ∧ a.1.val ≠ k := by
  simpa only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] using a.1.property

/-- One of the two vertices along a common label and the chosen pair i. -/
def crossVertex (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) : Outer G z :=
  (blockCoords G z hG i a.1.val (commonLabel_ne i j k a).1.symm (e, a.2)).val

theorem labelsAt_crossVertex (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) :
    labelsAt G z (crossVertex G hG z i j k a e).val =
      {fanCoords G hG z (i, e), selectedLabel G hG z (univ \ {i, j, k}) a} :=
  labelsAt_blockCoords G z hG i a.1.val (commonLabel_ne i j k a).1.symm (e, a.2)

theorem labelGroups_crossVertex (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) :
    labelGroups G z hG (crossVertex G hG z i j k a e) = {i, a.1.val} :=
  (mem_block G z hG _ _).mp
    (blockCoords G z hG i a.1.val (commonLabel_ne i j k a).1.symm (e, a.2)).property

private theorem crossVertex_false_ne_true (i j k : Fin 7) (a : CommonLabels i j k) :
    crossVertex G hG z i j k a false ≠ crossVertex G hG z i j k a true := by
  let e := blockCoords G z hG i a.1.val (commonLabel_ne i j k a).1.symm
  intro h
  have hPair : (false, a.2) = (true, a.2) := e.injective (Subtype.ext h)
  exact Bool.false_ne_true (congrArg Prod.fst hPair)

private theorem crossVertex_mem_third (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
    (a : CommonLabels i j k) (e : Bool) :
    crossVertex G hG z i j k a e ∈ disjointExterior G z hG {j, k} := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [labelGroups_crossVertex]
  simp only [Finset.disjoint_left, mem_insert, mem_singleton]
  rintro _ (rfl | rfl)
  · simp [hij, hik]
  · simp [(commonLabel_ne i j k a).2.1, (commonLabel_ne i j k a).2.2]

/-- The third window, away from the overlap, consists of the pairs of
vertices along i and each common label. -/
private theorem mem_third_eq_core_or_cross (i j k : Fin 7) (w : Outer G z)
    (hw : w ∈ disjointExterior G z hG {j, k}) :
    w ∈ disjointExterior G z hG {i, j, k} ∨
      ∃ a : CommonLabels i j k, ∃ e : Bool, w = crossVertex G hG z i j k a e := by
  have hAway := (Finset.mem_filter.mp hw).2
  by_cases hi : i ∈ labelGroups G z hG w
  · right
    obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi
    obtain ⟨q, hpq, hLabels⟩ := exists_other_label G z hG w p hp
    have hq : q ∈ labelsAt G z w.val := by rw [hLabels]; simp
    have hqGroup : fanGroup G z hG q ∈ labelGroups G z hG w :=
      Finset.mem_image_of_mem _ hq
    obtain ⟨⟨l, e⟩, rfl⟩ := (fanCoords G hG z).surjective p
    obtain ⟨⟨m, f⟩, rfl⟩ := (fanCoords G hG z).surjective q
    rw [fanGroup_coords] at hpi hqGroup
    subst l
    have hmi : m ≠ i := by
      have h := ne_group_of_labels G z hG w hp hq hpq
      simp only [fanGroup_coords] at h
      exact h.symm
    have hm : m ∈ (univ : Finset (Fin 7)) \ {i, j, k} := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | h)
      · exact hmi rfl
      · exact Finset.disjoint_left.mp hAway hqGroup (by simpa only [mem_insert, mem_singleton] using h)
    let a : CommonLabels i j k := (⟨m, hm⟩, f)
    exact ⟨a, e, labelsAt_injective G z hG (hLabels.trans (labelsAt_crossVertex G hG z i j k a e).symm)⟩
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩
    intro a ha hI
    simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | h
    · exact hi ha
    · exact Finset.disjoint_left.mp hAway ha (by simpa only [mem_insert, mem_singleton] using h)

theorem commonLabel_sum_of_twoWindow_support (i j k : Fin 7) (hjk : j ≠ k)
    (a : CommonLabels i j k) (y : Outer G z → K)
    (h₁ : ∀ w ∈ disjointExterior G z hG {i, j}, y w = 0)
    (h₂ : ∀ w ∈ disjointExterior G z hG {i, k}, y w = 0) :
    (fanIncidence G z *ᵥ y) (selectedLabel G hG z (univ \ {i, j, k}) a) =
      y (crossVertex G hG z i j k a false) + y (crossVertex G hG z i j k a true) := by
  classical
  let J : Finset (Fin 7) := univ \ {i, j, k}
  let b := selectedLabel G hG z J a
  let u := crossVertex G hG z i j k a false
  let v := crossVertex G hG z i j k a true
  have hNe : u ≠ v := crossVertex_false_ne_true G hG z i j k a
  have hAway := commonLabel_ne i j k a
  have hMem (e : Bool) : b ∈ labelsAt G z (crossVertex G hG z i j k a e).val := by
    rw [labelsAt_crossVertex]
    simp [b, J]
  have hZero (w : Outer G z) (hw : w ∉ ({u, v} : Finset (Outer G z))) :
      fanIncidence G z b w * y w = 0 := by
    by_cases hb : b ∈ labelsAt G z w.val
    · obtain ⟨p, -, hLabels⟩ := exists_other_label G z hG w b hb
      obtain ⟨⟨l, e⟩, rfl⟩ := (fanCoords G hG z).surjective p
      by_cases hl : l = i
      · subst l
        have he : w = crossVertex G hG z i j k a e := by
          apply labelsAt_injective G z hG
          change labelsAt G z w.val = labelsAt G z (crossVertex G hG z i j k a e).val
          rw [hLabels, labelsAt_crossVertex]
          exact Finset.pair_comm _ _
        cases e <;> simp [he, u, v] at hw
      · have hGroup : labelGroups G z hG w = {a.1.val, l} := by
          simp [labelGroups, hLabels, b, selectedLabel]
        have hIn (t : Fin 7) (ht : a.1.val ≠ t) (hlt : l ≠ t) :
            w ∈ disjointExterior G z hG {i, t} := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hGroup]
          simp only [Finset.disjoint_left, mem_insert, mem_singleton]
          rintro _ (rfl | rfl)
          · simp [hAway.1, ht]
          · simp [hl, hlt]
        have hValue : y w = 0 := by
          by_cases hlj : l = j
          · exact h₂ w (hIn k hAway.2.2 (hlj ▸ hjk))
          · exact h₁ w (hIn j hAway.2.1 hlj)
        rw [hValue, mul_zero]
    · rw [fanIncidence_entry, if_neg hb, zero_mul]
  change (∑ w, fanIncidence G z b w * y w) = y u + y v
  calc
    _ = ∑ w ∈ ({u, v} : Finset (Outer G z)), fanIncidence G z b w * y w := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun w _ => hZero w)
    _ = _ := by
      rw [Finset.sum_pair hNe]
      simp only [fanIncidence_entry, if_pos (hMem false), if_pos (hMem true), one_mul, u, v]

/-- Eight ordinary adjacency differences across the two i fibres,
one for each label available on the common support. -/
def crossAdjacencyDifferences (i j k : Fin 7) :
    Matrix (CommonLabels i j k) (↥(disjointExterior G z hG {i, j, k})) K :=
  of fun a w => G.adjMatrix K (crossVertex G hG z i j k a true).val w.val.val -
    G.adjMatrix K (crossVertex G hG z i j k a false).val w.val.val

theorem crossAdjacencyDifferences_mulVec (i j k : Fin 7)
    (x : disjointExterior G z hG {i, j, k} → K) (a : CommonLabels i j k) :
    let S := disjointExterior G z hG {i, j, k}
    let y := (correctedExterior G z).submatrix id (Subtype.val : S → Outer G z) *ᵥ x
    (crossAdjacencyDifferences G hG z i j k *ᵥ x) a =
      y (crossVertex G hG z i j k a false) - y (crossVertex G hG z i j k a true) := by
  dsimp only
  let S := disjointExterior G z hG {i, j, k}
  let u := crossVertex G hG z i j k a false
  let v := crossVertex G hG z i j k a true
  let D := correctedExterior G z
  change (∑ w : S, (G.adjMatrix K v.val w.val.val - G.adjMatrix K u.val w.val.val) * x w) =
    (∑ w : S, D u w.val * x w) - ∑ w : S, D v w.val * x w
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hNe (e : Bool) : crossVertex G hG z i j k a e ≠ w.val := by
    intro he
    have hTag := labelGroups_crossVertex G hG z i j k a e
    rw [he] at hTag
    have hIn : i ∈ labelGroups G z hG w.val := by rw [hTag]; simp
    have hSelected : i ∈ ({i, j, k} : Finset (Fin 7)) := by simp
    exact Finset.disjoint_left.mp (mem_filter.mp w.property).2 hIn hSelected
  change _ = correctedExterior G z u w.val * x w - correctedExterior G z v w.val * x w
  rw [correctedExterior_entry, correctedExterior_entry, if_neg (hNe false), if_neg (hNe true)]
  ring

set_option maxHeartbeats 800000 in
/-- The third set of corrected rows adds exactly the label balances
and the eight paired differences to the first two corrected windows. -/
theorem threeCorrectedWindows_kernel_eq_two_and_cross (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    (threeCorrectedWindows G hG z i j k).mulVecLin.ker =
      ((twoCorrectedWindows G hG z i j k).mulVecLin.ker ⊓
        (selectedFanIncidence G hG z (univ \ I) S).mulVecLin.ker) ⊓
        (crossAdjacencyDifferences G hG z i j k).mulVecLin.ker := by
  intro I S
  let W₁ := disjointExterior G z hG {i, j}
  let W₂ := disjointExterior G z hG {i, k}
  let W₃ := disjointExterior G z hG {j, k}
  let B := selectedFanIncidence G hG z (univ \ I) S
  let C := twoCorrectedWindows G hG z i j k
  let E := crossAdjacencyDifferences G hG z i j k
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change threeCorrectedWindows G hG z i j k *ᵥ x = 0 ↔ (C *ᵥ x = 0 ∧ B *ᵥ x = 0) ∧ E *ᵥ x = 0
  let D := (correctedExterior G z).submatrix id (Subtype.val : S → Outer G z)
  let y := D *ᵥ x
  have hC : C *ᵥ x = 0 ↔ correctedExteriorOn G z W₁ S *ᵥ x = 0 ∧
      correctedExteriorOn G z W₂ S *ᵥ x = 0 := fromRows_mulVec_zero_iff _ _ _
  have hThree : threeCorrectedWindows G hG z i j k *ᵥ x = 0 ↔
      correctedExteriorOn G z W₁ S *ᵥ x = 0 ∧ correctedExteriorOn G z W₂ S *ᵥ x = 0 ∧
        correctedExteriorOn G z W₃ S *ᵥ x = 0 := by
    simp only [threeCorrectedWindows, fromRows_mulVec_zero_iff]
    rfl
  have hB : zeroExtend S x ∈ balancedExterior G z ↔ B *ᵥ x = 0 := by
    apply balanced_zeroExtend_iff G hG z
    intro w hw a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (mem_filter.mp hw).2 ha⟩
  have hRows (W : Finset (Outer G z)) (h : correctedExteriorOn G z W S *ᵥ x = 0)
      (w : Outer G z) (hw : w ∈ W) : y w = 0 := congrFun h ⟨w, hw⟩
  have hDiff (a : CommonLabels i j k) :
      (E *ᵥ x) a = y (crossVertex G hG z i j k a false) - y (crossVertex G hG z i j k a true) :=
    crossAdjacencyDifferences_mulVec G hG z i j k x a
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := hThree.mp h
    refine ⟨⟨hC.mpr ⟨h₁, h₂⟩, hB.mp
      (threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x h)⟩, ?_⟩
    funext a
    rw [hDiff, hRows W₃ h₃ _ (crossVertex_mem_third G hG z i j k hij hik a false),
      hRows W₃ h₃ _ (crossVertex_mem_third G hG z i j k hij hik a true)]
    exact sub_self _
  · rintro ⟨⟨hTwo, hBalance⟩, hCross⟩
    obtain ⟨h₁, h₂⟩ := hC.mp hTwo
    have hFan : fanIncidence G z *ᵥ y = 0 := by
      have hZero : fanIncidence G z *ᵥ zeroExtend S x = 0 := LinearMap.mem_ker.mp (hB.mpr hBalance)
      funext a
      have h := fanIncidence_correctedExterior_apply G z hG (zeroExtend S x) a
      rw [mulVec_zeroExtend (correctedExterior G z) S x, hZero] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using h
    have hCrossZero (a : CommonLabels i j k) (e : Bool) : y (crossVertex G hG z i j k a e) = 0 := by
      have hSum := commonLabel_sum_of_twoWindow_support G hG z i j k hjk a y
        (hRows W₁ h₁) (hRows W₂ h₂)
      rw [hFan, Pi.zero_apply] at hSum
      have hEq := congrFun hCross a
      rw [hDiff, Pi.zero_apply] at hEq
      have hFalse : (2 : K) * y (crossVertex G hG z i j k a false) = 0 := by
        linear_combination hEq - hSum
      have hTrue : (2 : K) * y (crossVertex G hG z i j k a true) = 0 := by
        linear_combination -hEq - hSum
      cases e
      · exact (mul_eq_zero.mp hFalse).resolve_left (by decide)
      · exact (mul_eq_zero.mp hTrue).resolve_left (by decide)
    apply hThree.mpr
    refine ⟨h₁, h₂, ?_⟩
    funext w
    change y w.val = 0
    rcases mem_third_eq_core_or_cross G hG z i j k w.val w.property with hw | ⟨a, e, hw⟩
    · apply hRows W₁ h₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hw).2.mono_right (by simp)⟩
    · exact hw ▸ hCrossZero a e

/-- The increase in rank from the third window splits exactly into
the independent label balances and the independent paired differences
on the balanced kernel of the first two windows. -/
theorem threeCorrectedWindows_rank_from_two_and_cross (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let C := twoCorrectedWindows G hG z i j k
    let B := selectedFanIncidence G hG z (univ \ I) S
    let E := crossAdjacencyDifferences G hG z i j k
    let K₂ : Submodule K (S → K) := C.mulVecLin.ker ⊓ B.mulVecLin.ker
    C.rank + finrank K (B.mulVecLin.domRestrict C.mulVecLin.ker).range +
      finrank K (E.mulVecLin.domRestrict K₂).range = (threeCorrectedWindows G hG z i j k).rank := by
  intro I S C B E
  dsimp only
  let F := fromRows C B
  have hF : F.mulVecLin.ker = C.mulVecLin.ker ⊓ B.mulVecLin.ker := by
    ext x
    simp only [F, LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf,
      fromRows_mulVec_zero_iff]
  have hThree := threeCorrectedWindows_kernel_eq_two_and_cross G hG z i j k hij hik hjk
  dsimp only at hThree
  change (threeCorrectedWindows G hG z i j k).mulVecLin.ker =
    (C.mulVecLin.ker ⊓ B.mulVecLin.ker) ⊓ E.mulVecLin.ker at hThree
  rw [← hF] at hThree
  have h₁ := rank_add_restricted_range_eq C B F hF
  have h₂ := rank_add_restricted_range_eq F E (threeCorrectedWindows G hG z i j k) hThree
  rw [hF, ← h₁] at h₂
  exact h₂

/-- Rank charged by the second window, the available labels, the
eight cross differences, and the final opposite adjacency. -/
theorem twoCorrectedWindows_rank_budget (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let W := disjointExterior G z hG {i, j}
    let C := twoCorrectedWindows G hG z i j k
    let B := selectedFanIncidence G hG z (univ \ I) S
    let E := crossAdjacencyDifferences G hG z i j k
    let K₂ : Submodule K (S → K) := C.mulVecLin.ker ⊓ B.mulVecLin.ker
    let b := finrank K (B.mulVecLin.domRestrict C.mulVecLin.ker).range
    let d := finrank K (E.mulVecLin.domRestrict K₂).range
    let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict
      (threeCorrectedWindows G hG z i j k).mulVecLin.ker).range
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    5 + t + 2 * (C.rank - (correctedExteriorOn G z W S).rank + b + d + q) ≤ (seidel G).rank := by
  intro I S W C B E K₂ b d q t
  let a := (correctedExteriorOn G z W S).rank
  have hFirst : a ≤ C.rank := rank_submatrix_le C Sum.inl id
  have hRank := threeCorrectedWindows_rank_from_two_and_cross G hG z i j k hij hik hjk
  change C.rank + b + d = (threeCorrectedWindows G hG z i j k).rank at hRank
  have h := threeCorrectedWindows_rank_budget G hG z i j k hij hik hjk
  change 5 + t + 2 * ((threeCorrectedWindows G hG z i j k).rank - a + q) ≤ (seidel G).rank at h
  change 5 + t + 2 * (C.rank - a + b + d + q) ≤ (seidel G).rank
  omega

/-- At least three independent label or cross conditions exclude rank
36 even with a first window of rank 26. -/
theorem seidel_rank_ge_37_of_three_label_or_cross_conditions (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hWindow : 26 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let C := twoCorrectedWindows G hG z i j k
    let B := selectedFanIncidence G hG z (univ \ I) S
    let K₂ : Submodule K (S → K) := C.mulVecLin.ker ⊓ B.mulVecLin.ker
    3 ≤ finrank K (B.mulVecLin.domRestrict C.mulVecLin.ker).range +
      finrank K ((crossAdjacencyDifferences G hG z i j k).mulVecLin.domRestrict K₂).range →
        37 ≤ (seidel G).rank := by
  dsimp only
  intro hConditions
  have h := twoCorrectedWindows_rank_budget G hG z i j k hij hik hjk
  dsimp only at h
  omega

end

end FloodAsymmetryTwoWindows

end

namespace FloodAsymmetryWindowBalance
open Matrix Finset Module FloodAsymmetryExteriorOperator FloodAsymmetrySharedTriangles
open FloodAsymmetryThreeTriangles
open scoped BigOperators

noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Difference between the two leaves of a retained fan pair. -/
def pairCharge {I : Finset (Fin 7)} (j : I) : I × Bool → K :=
  Pi.single (j, false) 1 - Pi.single (j, true) 1

private theorem pairCharge_partner {I : Finset (Fin 7)} (j : I) (a : I × Bool) :
    pairCharge j (partner a) = -pairCharge j a := by
  rcases a with ⟨i,b⟩
  by_cases h : i=j
  · subst i
    cases b <;> simp [pairCharge, partner]
  · cases b <;> simp [pairCharge, partner, h]

private theorem pairCharge_dot {I : Finset (Fin 7)} (j : I) (x : I × Bool → K) :
    pairCharge j ⬝ᵥ x = x (j, false) - x (j, true) := by
  simp [pairCharge, sub_dotProduct, single_dotProduct]

private theorem rank_without_pairCharge {I : Finset (Fin 7)} (hI : I.card = 5) (j : I) :
    (labelForm I - vecMulVec (pairCharge j) (pairCharge j)).rank ≤ 8 := by
  classical
  let M := labelForm I - vecMulVec (pairCharge j) (pairCharge j)
  let f : (Bool → K) →ₗ[K] (I × Bool → K) :=
    LinearMap.pi (fun a => LinearMap.proj false + pairCharge j a • LinearMap.proj true)
  have hf (y : Bool → K) (a : I × Bool) : f y a = y false + pairCharge j a * y true := rfl
  have hfalse : pairCharge j (j, false) = 1 := by simp [pairCharge]
  have htrue : pairCharge j (j, true) = -1 := by simp [pairCharge]
  have hinj : Function.Injective f := by
    intro x y he
    have h₀ := congrFun he (j, false)
    have h₁ := congrFun he (j, true)
    simp only [hf, hfalse, htrue, one_mul, neg_one_mul] at h₀ h₁
    funext b
    cases b
    · linear_combination (4 : K)*h₀ + 4*h₁ - (by decide : (7 : K) = 0)*(x false-y false)
    · linear_combination (4 : K)*h₀ - 4*h₁ - (by decide : (7 : K) = 0)*(x true-y true)
  have hCard : Fintype.card (I × Bool) = 10 := by simp [Fintype.card_prod, hI]
  have hsum : ∑ a, pairCharge j a = 0 := by
    simp [pairCharge, Finset.sum_sub_distrib, Pi.single_apply]
  have hker : f.range ≤ M.mulVecLin.ker := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext a
    change ((labelForm I - vecMulVec (pairCharge j) (pairCharge j)) *ᵥ f y) a = 0
    rw [sub_mulVec, Pi.sub_apply, labelForm_mulVec, vecMulVec_mulVec]
    change 3 * f y a + f y (partner a) + (∑ i, f y i) -
      pairCharge j a * (pairCharge j ⬝ᵥ f y) = 0
    rw [pairCharge_dot]
    simp_rw [hf]
    rw [pairCharge_partner, hfalse, htrue, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    simp only [sum_const, card_univ, hCard, nsmul_eq_mul]
    linear_combination (by decide : (14 : K) = 0) * y false
  have hk := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_bool] at hk
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, hCard] at hdim
  change M.rank ≤ 8
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidableSigned (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

/-- The signed incidence of the two leaves is supported on the 16 arm sites. -/
def armCharge (I : Finset (Fin 7)) (j : I) : windowExterior G hG z I → K :=
  (windowIncidence G hG z I)ᵀ *ᵥ pairCharge j

/-- Removing the signed arm contribution saves one dimension on every genuine window. -/
theorem window_sub_armCharge_rank (I : Finset (Fin 7)) (hI : I.card = 5) (j : I) :
    (windowMatrix G hG z I - vecMulVec (armCharge G hG z I j) (armCharge G hG z I j)).rank + 6 ≤
      (seidel G).rank := by
  let B := windowIncidence G hG z I
  let D := vecMulVec (pairCharge j) (pairCharge j)
  let H := exteriorSchurOn G z (windowExterior G hG z I) (windowExterior G hG z I)
  let M := Bᵀ * ((labelForm I - D) * B)
  have he : windowMatrix G hG z I - vecMulVec (armCharge G hG z I j) (armCharge G hG z I j) = H + M := by
    rw [windowMatrix_eq_schur_add_correction]
    change H + Bᵀ * (labelForm I * B) - _ = H + Bᵀ * ((labelForm I - D) * B)
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc Bᵀ D B]
    simp only [D, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, armCharge, B, mulVec_transpose]
    abel
  have hM : M.rank ≤ 8 :=
    (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans (rank_without_pairCharge hI j))
  have hH : H.rank ≤ (exteriorSchur G z).rank := rank_submatrix_le _ _ _
  have hs := Submodule.finrank_mono (LinearMap.range_add_le H.mulVecLin M.mulVecLin)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq H.mulVecLin.range M.mulVecLin.range
  rw [← Matrix.mulVecLin_add] at hs
  change (H+M).rank ≤ _ at hs
  change _ + _ = H.rank + M.rank at hu
  have hg := exteriorSchur_rank_add G z hG
  rw [he]
  omega

/-- A collection of column probes whose signed incidence vanishes has the same sharper bound. -/
theorem balanced_arm_columns_rank {W : Type*} [Fintype W]
    (I : Finset (Fin 7)) (hI : I.card = 5) (j : I)
    (T : Matrix (windowExterior G hG z I) W K)
    (hz : Tᵀ *ᵥ armCharge G hG z I j = 0) :
    (Tᵀ * (windowMatrix G hG z I * T)).rank + 6 ≤ (seidel G).rank := by
  let H := windowMatrix G hG z I
  let h := armCharge G hG z I j
  have eq : Tᵀ * ((H - vecMulVec h h) * T) = Tᵀ * (H * T) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc Tᵀ (vecMulVec h h) T,
      Matrix.mul_vecMulVec, show Tᵀ *ᵥ h = 0 from hz, Matrix.zero_vecMulVec, Matrix.zero_mul, sub_zero]
  have hle : (Tᵀ * ((H - vecMulVec h h) * T)).rank ≤ (H - vecMulVec h h).rank :=
    (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  rw [eq] at hle
  exact (Nat.add_le_add_right hle 6).trans (window_sub_armCharge_rank G hG z I hI j)

/-- Two adjacent opposite sites sharing a leaf bound the cross count of two
deficit-two cuts.  The column sum of their rooted projector has energy 20. -/
theorem side_pair_cut_cross_le_seventyTwo {I : Type*} [Fintype I]
    (P : Matrix I I ℤ) (hP : Pᵀ = P) (hsq : P * P = (56 : ℤ) • P)
    (h w : I → ℤ) (he : P *ᵥ h = (56 : ℤ) • h)
    (hmarks : 4 ≤ w ⬝ᵥ h) (hside : w ⬝ᵥ (P *ᵥ w) = 20)
    (cross : ℤ) (hnorm : h ⬝ᵥ h = 14 * (76 - cross)) : cross ≤ 72 := by
  have hs (u v : I → ℤ) : u ⬝ᵥ (P *ᵥ v) = (P *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP]
  have hcol : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = 1120 := by
    rw [hs, mulVec_mulVec, hsq, smul_mulVec, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (P *ᵥ w) w, hside]
    norm_num
  have hm : h ⬝ᵥ (P *ᵥ w) = 56 * (w ⬝ᵥ h) := by
    rw [hs, he, smul_dotProduct, smul_eq_mul, dotProduct_comm h w]
  have hcs : (h ⬝ᵥ (P *ᵥ w)) ^ 2 ≤ (h ⬝ᵥ h) * ((P *ᵥ w) ⬝ᵥ (P *ᵥ w)) := by
    simpa only [dotProduct, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (P *ᵥ w))
  rw [hm, hnorm, hcol] at hcs
  have hdot : (224 : ℤ) ≤ 56 * (w ⬝ᵥ h) := by omega
  have hle := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 224) hdot 2
  nlinarith

/-- Four short directions in a square field lattice, under the frame bound of 28. -/
theorem square_field_defect_count (a b c d : ℤ) (ha : a ≤ 4) (hb : b ≤ 4)
    (h₁ : a+c+d ≤ 7) (h₂ : b+c+d ≤ 7)
    (hdet : (c-d)^2 ≤ (7-a-c-d)*(7-b-c-d)) : a+b+c+d ≤ 10 := by
  by_contra! h
  have hs : c+d = 3 := by omega
  have hA : a = 4 := by omega
  have hB : b = 4 := by omega
  have hzero : 7-a-c-d = 0 := by omega
  rw [hzero, zero_mul] at hdet
  have heq : (c-d)^2 = 0 := le_antisymm hdet (sq_nonneg _)
  have he := (sq_eq_zero_iff).mp heq
  omega

/-- Two sites requiring eight positive neighbors each cannot share a twelve-site support. -/
theorem crowded_positive_support {V : Type*} [DecidableEq V] (s t : Finset V)
    (hs : 8 ≤ s.card) (ht : 8 ≤ t.card) (hu : (s ∪ t).card ≤ 12)
    (hc : (s ∩ t).card ≤ 2) : False := by
  have h := Finset.card_union_add_card_inter s t
  omega

end
end FloodAsymmetryWindowBalance

section

/-!
# Eliminating the label rows from the two-window Gram matrix

The omitted vertices have either a label in the first group or one label
in each of the second and third groups. Their fourteen label rows have
Gram determinant six modulo seven.
-/

namespace FloodAsymmetryRemainingGram

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryBalancedWindows FloodAsymmetryTwoWindows FloodAsymmetryOppositeCut
open FloodAsymmetryKernelLift
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

abbrev remainingExterior (i j k : Fin 7) : Finset (Outer G z) :=
  univ \ (disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k})

def remainingIncidence (i j k : Fin 7) :
    Matrix (Fan G z) (↥(remainingExterior G hG z i j k)) K :=
  (fanIncidence G z).submatrix id Subtype.val

def remainingLabelGram (i j k : Fin 7) : Matrix (Fan G z) (Fan G z) K :=
  let B := remainingIncidence G hG z i j k
  B * Bᵀ

private def remainingGroupEdge (i j k a b : Fin 7) : Prop :=
  a ≠ b ∧ (a = i ∨ b = i ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = j))

private instance (i j k a b : Fin 7) : Decidable (remainingGroupEdge i j k a b) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ (_ ∧ _) ∨ (_ ∧ _))))

private theorem mem_remaining_of_labels (i j k : Fin 7) (hjk : j ≠ k) (w : Outer G z) (a b : Fan G z)
    (hab : a ≠ b) (hLabels : labelsAt G z w.val = {a, b}) :
    w ∈ remainingExterior G hG z i j k ↔
      remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG b) := by
  have hGroups : labelGroups G z hG w = {fanGroup G z hG a, fanGroup G z hG b} := by
    simp [labelGroups, hLabels]
  have hNe := ne_group_of_labels G z hG w (a := a) (b := b)
    (by simp [hLabels]) (by simp [hLabels]) hab
  have hA : ¬(fanGroup G z hG a = j ∧ fanGroup G z hG a = k) := fun h => hjk (h.1.symm.trans h.2)
  have hB : ¬(fanGroup G z hG b = j ∧ fanGroup G z hG b = k) := fun h => hjk (h.1.symm.trans h.2)
  simp only [remainingExterior, mem_sdiff, mem_univ, true_and, mem_union, disjointExterior,
    mem_filter, hGroups, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    remainingGroupEdge]
  tauto

private theorem remainingLabelGram_off_diagonal (i j k : Fin 7) (hjk : j ≠ k) (a b : Fan G z) (hab : a ≠ b) :
    remainingLabelGram G hG z i j k a b =
      if remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG b) then 1 else 0 := by
  let R := remainingExterior G hG z i j k
  let B := remainingIncidence G hG z i j k
  let edge := remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG b)
  have hPair (w : Outer G z) (ha : a ∈ labelsAt G z w.val) (hb : b ∈ labelsAt G z w.val) :
      labelsAt G z w.val = {a, b} := by
    apply (Finset.eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha, by simpa using hb⟩) ?_).symm
    rw [card_labelsAt G z hG w, card_pair hab]
  change (B * Bᵀ) a b = if edge then 1 else 0
  dsimp only [B, remainingIncidence]
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, fanIncidence_entry]
  by_cases he : edge
  · have hGroup : fanGroup G z hG a ≠ fanGroup G z hG b := he.1
    obtain ⟨v, hv⟩ := exists_outer_with_labels G z hG a b hab
      (fun h => hGroup (by rw [← (fanPairing_adj G hG z a b).mp h, fanGroup_mate]))
    let vR : R := ⟨v, (mem_remaining_of_labels G hG z i j k hjk v a b hab hv).mpr he⟩
    rw [if_pos he, Finset.sum_eq_single vR]
    · simp [vR, hv]
    · intro w _ hw
      by_cases ha : a ∈ labelsAt G z w.val.val
      · have hb : b ∉ labelsAt G z w.val.val := fun hb =>
          hw (Subtype.ext (labelsAt_injective G z hG ((hPair w.val ha hb).trans hv.symm)))
        simp [ha, hb]
      · simp [ha]
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro w _
    by_cases ha : a ∈ labelsAt G z w.val.val
    · have hb : b ∉ labelsAt G z w.val.val := fun hb =>
        he ((mem_remaining_of_labels G hG z i j k hjk w.val a b hab (hPair w.val ha hb)).mp w.property)
      simp [ha, hb]
    · simp [ha]

private theorem remainingLabelGram_row_sum (i j k : Fin 7) (a : Fan G z) :
    (∑ b, remainingLabelGram G hG z i j k a b) =
      2 * remainingLabelGram G hG z i j k a a := by
  let B := remainingIncidence G hG z i j k
  change (∑ b, (B * Bᵀ) a b) = 2 * (B * Bᵀ) a a
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  have hCol : (∑ b, B b w) = 2 := fanIncidence_column_sum G z hG w.val
  rw [hCol]
  change _ = _
  simp only [B, remainingIncidence, submatrix_apply, id_eq, fanIncidence_entry]
  split <;> simp [mul_comm]

private def labelDegree (i j k a : Fin 7) : K :=
  if a = i then 12 else if a = j ∨ a = k then 4 else 2

private theorem sum_by_three_groups (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 7 → K) (c : K) (hConst : ∀ u ∉ ({i, j, k} : Finset (Fin 7)), f u = c) :
    (∑ a : Fan G z, f (fanGroup G z hG a)) = 2 * f i + 2 * f j + 2 * f k + 8 * c := by
  let I : Finset (Fin 7) := {i, j, k}
  have hCard : ((univ : Finset (Fin 7)) \ I).card = 4 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hI : I.card = 3 := card_group_triple i j k hij hik hjk
    rw [hI]
  have hSum : (∑ u : Fin 7, f u) = f i + f j + f k + 4 * c := by
    rw [← Finset.sum_sdiff (f := f) (subset_univ I), show (∑ u ∈ I, f u) = f i + f j + f k by
      simp [I, sum_insert, hij, hik, hjk, add_assoc]]
    rw [show (∑ u ∈ (univ : Finset (Fin 7)) \ I, f u) = 4 * c by
      calc
        _ = ∑ _u ∈ (univ : Finset (Fin 7)) \ I, c := Finset.sum_congr rfl
          (fun u hu => hConst u (mem_sdiff.mp hu).2)
        _ = 4 * c := by simp [hCard, nsmul_eq_mul]]
    ring
  rw [← Equiv.sum_comp (fanCoords G hG z) (fun a => f (fanGroup G z hG a)), Fintype.sum_prod_type]
  simp only [fanGroup_coords, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  rw [hSum]
  ring

private theorem labelDegree_eq_edge_sum (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a : Fin 7) :
    (∑ b : Fan G z, if remainingGroupEdge i j k a (fanGroup G z hG b) then (1 : K) else 0) =
      labelDegree i j k a := by
  let f (b : Fin 7) : K := if remainingGroupEdge i j k a b then 1 else 0
  have hConst : ∀ b ∉ ({i, j, k} : Finset (Fin 7)), f b = if a = i then 1 else 0 := by
    intro b hb
    simp only [mem_insert, mem_singleton, not_or] at hb
    by_cases hai : a = i
    · simp [f, remainingGroupEdge, hai, Ne.symm hb.1]
    · simp [f, remainingGroupEdge, hai, hb.1, hb.2.1, hb.2.2]
  change (∑ b : Fan G z, f (fanGroup G z hG b)) = _
  rw [sum_by_three_groups G hG z i j k hij hik hjk f _ hConst]
  by_cases hi : a = i
  · simp [hi, f, labelDegree, remainingGroupEdge, hij, hik]
    decide
  by_cases hj : a = j
  · simp [hj, f, labelDegree, remainingGroupEdge, hjk, Ne.symm hij, Ne.symm hik]
    decide
  by_cases hk : a = k
  · simp [hk, f, labelDegree, remainingGroupEdge, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
    decide
  simp [f, labelDegree, remainingGroupEdge, hi, hj, hk, Ne.symm hij, Ne.symm hik]

private theorem remainingLabelGram_eq (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    remainingLabelGram G hG z i j k =
      diagonal (fun a => labelDegree i j k (fanGroup G z hG a)) +
        of (fun a b => if remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG b) then 1 else 0) := by
  let N := remainingLabelGram G hG z i j k
  let d := fun a => labelDegree i j k (fanGroup G z hG a)
  let M := diagonal d +
    of (fun a b => if remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG b) then 1 else 0)
  have hOff (a b : Fan G z) (hab : a ≠ b) : N a b = M a b := by
    rw [show N a b = _ from remainingLabelGram_off_diagonal G hG z i j k hjk a b hab]
    simp [M, diagonal_apply_ne _ hab]
  have hRow (a : Fan G z) : (∑ b, M a b) = 2 * M a a := by
    have hNo : ¬remainingGroupEdge i j k (fanGroup G z hG a) (fanGroup G z hG a) := by
      simp [remainingGroupEdge]
    simp only [M, Matrix.add_apply, of_apply, if_neg hNo, add_zero, diagonal_apply_eq, Finset.sum_add_distrib]
    rw [show (∑ b, diagonal d a b) = d a by simp [diagonal_apply],
      labelDegree_eq_edge_sum G hG z i j k hij hik hjk (fanGroup G z hG a)]
    ring
  change N = M
  ext a b
  by_cases hab : a = b
  · subst b
    have hDiff : (∑ b, (N a b - M a b)) = N a a - M a a := by
      apply Finset.sum_eq_single a
      · intro b _ hb
        rw [hOff a b hb.symm, sub_self]
      · simp
    rw [Finset.sum_sub_distrib, show (∑ b, N a b) = 2 * N a a from
      remainingLabelGram_row_sum G hG z i j k a, hRow] at hDiff
    linear_combination hDiff
  · exact hOff a b hab

private def incidenceFlags (i j k a : Fin 7) : Fin 4 → K :=
  ![if a = i then 1 else 0, if a = i then 0 else 1, if a = j then 1 else 0, if a = k then 1 else 0]

private def pairedIncidenceFlags (i j k a : Fin 7) : Fin 4 → K :=
  ![if a = i then 0 else 1, if a = i then 1 else 0, if a = k then 1 else 0, if a = j then 1 else 0]

private theorem degreeDiagonal_det (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (diagonal (fun a : Fan G z => labelDegree i j k (fanGroup G z hG a))).det = 1 := by
  let f (a : Fin 7) := labelDegree i j k a
  let I : Finset (Fin 7) := {i, j, k}
  have hCard : ((univ : Finset (Fin 7)) \ I).card = 4 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [show I.card = 3 from card_group_triple i j k hij hik hjk]
  rw [det_diagonal, ← Equiv.prod_comp (fanCoords G hG z)
      (fun a => labelDegree i j k (fanGroup G z hG a)), Fintype.prod_prod_type]
  simp only [fanGroup_coords, Fintype.prod_bool]
  change (∏ a : Fin 7, f a * f a) = 1
  rw [← Finset.prod_sdiff (f := fun a => f a * f a) (subset_univ I)]
  have hRest : (∏ a ∈ (univ : Finset (Fin 7)) \ I, f a * f a) = (2 * 2 : K) ^ 4 := by
    calc
      _ = ∏ _a ∈ (univ : Finset (Fin 7)) \ I, (2 * 2 : K) := by
        apply Finset.prod_congr rfl
        intro a ha
        have hn := (mem_sdiff.mp ha).2
        simp only [I, mem_insert, mem_singleton, not_or] at hn
        simp [f, labelDegree, hn.1, hn.2.1, hn.2.2]
      _ = _ := by simp [hCard]
  rw [hRest]
  simp [I, f, labelDegree, prod_insert, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  decide

/-- The determinant comes from the diagonal label degrees and a correction
through four indicator columns for the edges between the groups. -/
theorem remainingLabelGram_det (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (remainingLabelGram G hG z i j k).det = 6 := by
  let d := fun a : Fan G z => labelDegree i j k (fanGroup G z hG a)
  let D := diagonal d
  let X : Matrix (Fan G z) (Fin 4) K := of fun a => incidenceFlags i j k (fanGroup G z hG a)
  let Y : Matrix (Fin 4) (Fan G z) K := of fun u a => pairedIncidenceFlags i j k (fanGroup G z hG a) u
  have hFactor : remainingLabelGram G hG z i j k = D + X * Y := by
    rw [remainingLabelGram_eq G hG z i j k hij hik hjk]
    congr 1
    ext a b
    let u := fanGroup G z hG a
    let v := fanGroup G z hG b
    simp only [X, Y, mul_apply, of_apply, Fin.sum_univ_four]
    change (if remainingGroupEdge i j k u v then (1 : K) else 0) =
      (incidenceFlags i j k u 0 * pairedIncidenceFlags i j k v 0 +
      incidenceFlags i j k u 1 * pairedIncidenceFlags i j k v 1 +
      incidenceFlags i j k u 2 * pairedIncidenceFlags i j k v 2 +
      incidenceFlags i j k u 3 * pairedIncidenceFlags i j k v 3)
    by_cases hui : u = i
    · subst u
      simp [incidenceFlags, pairedIncidenceFlags, remainingGroupEdge]
      grind
    by_cases hvi : v = i
    · simp [incidenceFlags, pairedIncidenceFlags, remainingGroupEdge, hvi, hui, hij, hik]
    by_cases huj : u = j
    · subst u
      simp [incidenceFlags, pairedIncidenceFlags, remainingGroupEdge, hvi]
      grind
    by_cases huk : u = k
    · subst u
      simp [incidenceFlags, pairedIncidenceFlags, remainingGroupEdge, hvi]
      grind
    simp [incidenceFlags, pairedIncidenceFlags, remainingGroupEdge, hui, hvi, huj, huk]
  have hDiag : D.det = 1 := degreeDiagonal_det G hG z i j k hij hik hjk
  have hUnit : IsUnit D.det := by rw [hDiag]; exact isUnit_one
  have hInv : D⁻¹ = diagonal (fun a => (d a)⁻¹) := by
    let D' := diagonal (fun a => (d a)⁻¹)
    have hMul : D * D' = 1 := by
      dsimp only [D, D']
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      change d a * (d a)⁻¹ = 1
      apply mul_inv_cancel₀
      simp only [d, labelDegree]
      split <;> (try split) <;> decide
    have hCancel := D.nonsing_inv_mul_cancel_left D' hUnit
    rwa [hMul, Matrix.mul_one] at hCancel
  have hSmall : Y * D⁻¹ * X = !![0, 5, 4, 4; 6, 0, 0, 0; 0, 4, 0, 4; 0, 4, 4, 0] := by
    rw [hInv]
    ext u v
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    let f (a : Fin 7) := pairedIncidenceFlags i j k a u * (labelDegree i j k a)⁻¹ * incidenceFlags i j k a v
    let c := (![1, 0, 0, 0] : Fin 4 → K) u * (2 : K)⁻¹ * (![0, 1, 0, 0] : Fin 4 → K) v
    have hConst : ∀ a ∉ ({i, j, k} : Finset (Fin 7)), f a = c := by
      intro a ha
      simp only [mem_insert, mem_singleton, not_or] at ha
      simp [f, c, pairedIncidenceFlags, incidenceFlags, labelDegree, ha.1, ha.2.1, ha.2.2]
    change (∑ a : Fan G z, f (fanGroup G z hG a)) = _
    rw [sum_by_three_groups G hG z i j k hij hik hjk f c hConst]
    have hTwo : (2 : K)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have hFour : (4 : K)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    have hTwelve : (12 : K)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    fin_cases u <;> fin_cases v <;>
      simp [f, c, pairedIncidenceFlags, incidenceFlags, labelDegree,
        hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk, hTwo, hFour, hTwelve] <;> decide
  rw [hFactor, Matrix.det_add_mul X Y hUnit, hDiag, one_mul, hSmall]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

theorem remainingLabelGram_det_isUnit (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : IsUnit (remainingLabelGram G hG z i j k).det := by
  rw [remainingLabelGram_det G hG z i j k hij hik hjk]
  exact isUnit_iff_ne_zero.mpr (by decide)

theorem remainingLabelGram_pair_difference (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (x : Fan G z → K) :
    let N := remainingLabelGram G hG z i j k
    let a := fanCoords G hG z (i, false)
    let b := fanCoords G hG z (i, true)
    (N *ᵥ x) a - (N *ᵥ x) b = 12 * (x a - x b) := by
  dsimp only
  let N := remainingLabelGram G hG z i j k
  have hRow (e : Bool) (a : Fan G z) :
      N (fanCoords G hG z (i, e)) a =
        (if fanCoords G hG z (i, e) = a then 12 else 0) +
          (if i ≠ fanGroup G z hG a then 1 else 0) := by
    change remainingLabelGram G hG z i j k _ _ = _
    rw [remainingLabelGram_eq G hG z i j k hij hik hjk]
    simp only [Matrix.add_apply, diagonal_apply, of_apply, labelDegree, remainingGroupEdge,
      fanGroup_coords, if_true, true_or, and_true]
  change (N *ᵥ x) _ - (N *ᵥ x) _ = _
  simp only [mulVec, dotProduct, hRow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, if_true]
  ring

/-- On the common pair, neither visible window contains a label. The
corrected column sums over the remaining rows vanish there as well. -/
theorem twoWindowRemainingIncidence_zero_at_common_pair (i j k : Fin 7) (e : Bool)
    (w : ↥(disjointExterior G z hG {i, j, k})) :
    twoWindowRemainingIncidence G hG z i j k (fanCoords G hG z (i, e)) w = 0 := by
  let S := disjointExterior G z hG {i, j, k}
  let a := fanCoords G hG z (i, e)
  have hEntry (J : Finset (Fin 7)) (hi : i ∈ J) (v : ↥(disjointExterior G z hG J))
      (b : Fan G z) (hb : fanGroup G z hG b = i) : fanIncidence G z b v.val = 0 := by
    rw [fanIncidence_entry]
    apply if_neg
    intro hm
    exact disjoint_left.mp (mem_filter.mp v.property).2
      (show i ∈ labelGroups G z hG v.val from hb ▸ mem_image_of_mem _ hm) hi
  have ha : fanGroup G z hG a = i := by simp [a]
  have hComp : fanGroup G z hG ((fanPairing G hG z).partner a) = i := by
    rw [fanGroup_mate, ha]
  have hProd (J : Finset (Fin 7)) (hi : i ∈ J) :
      let W := disjointExterior G z hG J
      ((fanIncidence G z).submatrix id (Subtype.val : W → Outer G z) *
        correctedExteriorOn G z W S) a w = 0 := by
    dsimp only
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro v _
    rw [submatrix_apply, id_eq, hEntry J hi v a ha, zero_mul]
  change twoWindowRemainingIncidence G hG z i j k a w = _
  simp only [twoWindowRemainingIncidence, Matrix.add_apply, Matrix.sub_apply, of_apply]
  rw [hEntry _ (by simp) w a ha, hEntry _ (by simp) w _ hComp,
    hProd {i, j, k} (by simp), hProd {i, j} (by simp), hProd {i, k} (by simp)]
  simp

section Projection

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The projection onto the label kernel, when the label Gram is invertible. -/
def labelKernelProjection (B : Matrix L R K) : Matrix R R K :=
  1 - Bᵀ * ((B * Bᵀ)⁻¹ * B)

theorem labelKernelProjection_transpose (B : Matrix L R K) :
    (labelKernelProjection B)ᵀ = labelKernelProjection B := by
  have hSymm : (B * Bᵀ)ᵀ = B * Bᵀ := by simp [transpose_mul]
  simp only [labelKernelProjection, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hSymm, Matrix.mul_assoc]

theorem mul_labelKernelProjection (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det) :
    B * labelKernelProjection B = 0 := by
  rw [labelKernelProjection, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc B Bᵀ ((B * Bᵀ)⁻¹ * B),
    Matrix.mul_nonsing_inv_cancel_left _ B hB, sub_self]

theorem labelKernelProjection_mul_transpose (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det) :
    labelKernelProjection B * Bᵀ = 0 := by
  have h := congrArg Matrix.transpose (mul_labelKernelProjection B hB)
  rwa [transpose_mul, labelKernelProjection_transpose, transpose_zero] at h

theorem labelKernelProjection_fixes (B : Matrix L R K) (x : R → K) (hx : B *ᵥ x = 0) :
    labelKernelProjection B *ᵥ x = x := by
  rw [labelKernelProjection, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx,
    mulVec_zero, mulVec_zero, sub_zero]

theorem labelKernelProjection_mul_self (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det) :
    labelKernelProjection B * labelKernelProjection B = labelKernelProjection B := by
  nth_rw 1 [labelKernelProjection]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Bᵀ,
    Matrix.mul_assoc ((B * Bᵀ)⁻¹), mul_labelKernelProjection B hB, Matrix.mul_zero,
    Matrix.mul_zero, sub_zero]

theorem labelKernelProjection_rank_add (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det) :
    (labelKernelProjection B).rank + Fintype.card L = Fintype.card R := by
  have hN : (B * Bᵀ).rank = Fintype.card L :=
    rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hB)
  have hRank : B.rank = Fintype.card L := le_antisymm (rank_le_card_height B)
    (hN.symm.le.trans (rank_mul_le_left B Bᵀ))
  have hRange : (labelKernelProjection B).mulVecLin.range = B.mulVecLin.ker := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      change B *ᵥ (labelKernelProjection B *ᵥ x) = 0
      rw [mulVec_mulVec, mul_labelKernelProjection B hB, zero_mulVec]
    · intro x hx
      exact ⟨x, labelKernelProjection_fixes B x (LinearMap.mem_ker.mp hx)⟩
  rw [Matrix.rank, hRange, ← hRank, add_comm, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

theorem labelKernelProjection_gram {S : Type*} (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det)
    (E : Matrix R S K) :
    (labelKernelProjection B * E)ᵀ * (labelKernelProjection B * E) =
      Eᵀ * (labelKernelProjection B * E) := by
  rw [transpose_mul, labelKernelProjection_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (labelKernelProjection B), labelKernelProjection_mul_self B hB]

theorem labelKernelProjection_dot (B : Matrix L R K) (hB : IsUnit (B * Bᵀ).det) (x y : R → K) :
    x ⬝ᵥ y =
      (labelKernelProjection B *ᵥ x) ⬝ᵥ (labelKernelProjection B *ᵥ y) +
        (B *ᵥ x) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ y)) := by
  let P := labelKernelProjection B
  have hDot : (P *ᵥ x) ⬝ᵥ (P *ᵥ y) = x ⬝ᵥ (P *ᵥ y) := by
    rw [dotProduct_comm (P *ᵥ x) (P *ᵥ y), dotProduct_mulVec, ← mulVec_transpose,
      show Pᵀ = P from labelKernelProjection_transpose B, mulVec_mulVec,
      show P * P = P from labelKernelProjection_mul_self B hB, dotProduct_comm]
  rw [hDot, show P = 1 - Bᵀ * ((B * Bᵀ)⁻¹ * B) from rfl, sub_mulVec, one_mulVec,
    dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm _ (B *ᵥ x), sub_add_cancel]

end Projection

/-- Projection orthogonal to all remaining label rows. -/
def remainingProjection (i j k : Fin 7) :
    Matrix (↥(remainingExterior G hG z i j k)) (↥(remainingExterior G hG z i j k)) K :=
  labelKernelProjection (remainingIncidence G hG z i j k)

private theorem remainingProjection_transpose (i j k : Fin 7) :
    (remainingProjection G hG z i j k)ᵀ = remainingProjection G hG z i j k :=
  labelKernelProjection_transpose (remainingIncidence G hG z i j k)

private theorem remainingProjection_rank_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (remainingProjection G hG z i j k).rank ≤ 14 := by
  let R := remainingExterior G hG z i j k
  let B := remainingIncidence G hG z i j k
  let P := remainingProjection G hG z i j k
  have hCardFan : Fintype.card (Fan G z) = 14 := by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hG.regular z]
  have hCardR : Fintype.card (↥R) = 28 := by
    rw [Fintype.card_coe]
    exact card_two_windows_remaining G hG z i j k hij hik hjk
  have hRank := labelKernelProjection_rank_add B
    (remainingLabelGram_det_isUnit G hG z i j k hij hik hjk)
  change P.rank + Fintype.card (Fan G z) = Fintype.card (↥R) at hRank
  rw [hCardFan, hCardR] at hRank
  change P.rank ≤ 14
  omega

/-- The Gram matrix after eliminating the label directions from the
predicted Gram. It uses the two windows and their labels only. -/
def twoWindowResidualGram (i j k : Fin 7) :
    Matrix (↥(disjointExterior G z hG {i, j, k})) (↥(disjointExterior G z hG {i, j, k})) K :=
  let N := remainingLabelGram G hG z i j k
  let T := twoWindowRemainingIncidence G hG z i j k
  (twoWindowRemainingGram G hG z i j k).toBlocks₂₂ - Tᵀ * (N⁻¹ * T)

theorem twoWindowResidualGram_eq (i j k : Fin 7) :
    let S := disjointExterior G z hG {i, j, k}
    let E := correctedExteriorOn G z (remainingExterior G hG z i j k) S
    twoWindowResidualGram G hG z i j k = Eᵀ * (remainingProjection G hG z i j k * E) := by
  dsimp only
  let S := disjointExterior G z hG {i, j, k}
  let R := remainingExterior G hG z i j k
  let E := correctedExteriorOn G z R S
  let B := remainingIncidence G hG z i j k
  let N := remainingLabelGram G hG z i j k
  let T := twoWindowRemainingIncidence G hG z i j k
  have hFactor : twoWindowRemainingGram G hG z i j k = (fromCols Bᵀ E)ᵀ * fromCols Bᵀ E :=
    twoWindowRemainingGram_factorization G hG z i j k
  have hInc : T = B * E := twoWindowRemainingIncidence_eq G hG z i j k
  have hBottom : (twoWindowRemainingGram G hG z i j k).toBlocks₂₂ = Eᵀ * E := by
    rw [hFactor, transpose_fromCols, transpose_transpose, fromRows_mul_fromCols]
    rfl
  change (twoWindowRemainingGram G hG z i j k).toBlocks₂₂ - Tᵀ * (N⁻¹ * T) =
    Eᵀ * ((1 - Bᵀ * (N⁻¹ * B)) * E)
  rw [hBottom, hInc, transpose_mul]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]

theorem twoWindowResidualGram_rank_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (twoWindowResidualGram G hG z i j k).rank ≤ 14 := by
  rw [twoWindowResidualGram_eq G hG z]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans
    (remainingProjection_rank_le G hG z i j k hij hik hjk))

/-- On fourteen common coordinates, the residual Gram determinant
multiplied by six must be a square, since the augmented columns are square. -/
theorem twoWindowResidualGram_det_principal_14 (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 14 → (↥(disjointExterior G z hG {i, j, k}))) :
    ∃ a : K, 6 * ((twoWindowResidualGram G hG z i j k).submatrix f f).det = a ^ 2 := by
  let R := remainingExterior G hG z i j k
  let S := disjointExterior G z hG {i, j, k}
  let B := remainingIncidence G hG z i j k
  let N := remainingLabelGram G hG z i j k
  let P := remainingProjection G hG z i j k
  let E := correctedExteriorOn G z R S
  let Z := E.submatrix id f
  let Y := fromRows B Zᵀ
  have hCardFan : Fintype.card (Fan G z) = 14 := by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hG.regular z]
  have hCard : Fintype.card (Fan G z ⊕ Fin 14) = Fintype.card (↥R) := by
    rw [Fintype.card_sum, Fintype.card_fin, hCardFan, Fintype.card_coe]
    exact (card_two_windows_remaining G hG z i j k hij hik hjk).symm
  have hY : Y * Yᵀ = fromBlocks N (B * Z) (B * Z)ᵀ (Zᵀ * Z) := by
    simp only [Y, transpose_fromRows, transpose_transpose, fromRows_mul_fromCols, transpose_mul]
    rfl
  have hSubmatrix : (twoWindowResidualGram G hG z i j k).submatrix f f = Zᵀ * (P * Z) := by
    rw [twoWindowResidualGram_eq G hG z]
    ext a b
    simp only [Z, E, R, S, P, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, Matrix.mul_apply]
  have hSchur : Zᵀ * Z - (B * Z)ᵀ * N⁻¹ * (B * Z) = Zᵀ * (P * Z) := by
    change _ = Zᵀ * ((1 - Bᵀ * (N⁻¹ * B)) * Z)
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.transpose_mul, Matrix.mul_assoc]
  letI : Invertible N := N.invertibleOfIsUnitDet (remainingLabelGram_det_isUnit G hG z i j k hij hik hjk)
  obtain ⟨a, ha⟩ := det_gram_is_square Y hCard
  rw [hY, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hSchur, ← hSubmatrix,
    show N.det = 6 from remainingLabelGram_det G hG z i j k hij hik hjk] at ha
  exact ⟨a, ha⟩

/-- The common-column vectors annihilated by both visible windows
and balanced on their eight available labels. -/
def balancedTwoWindowKernel (i j k : Fin 7) :
    Submodule K (↥(disjointExterior G z hG {i, j, k}) → K) :=
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  (twoCorrectedWindows G hG z i j k).mulVecLin.ker ⊓
    (selectedFanIncidence G hG z (univ \ I) S).mulVecLin.ker

private theorem commonColumn_balanced_zeroExtend_iff (i j k : Fin 7)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    zeroExtend S x ∈ balancedExterior G z ↔ selectedFanIncidence G hG z (univ \ I) S *ᵥ x = 0 := by
  dsimp only
  apply balanced_zeroExtend_iff G hG z
  intro w hw a ha
  exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (mem_filter.mp hw).2 ha⟩

private theorem twoWindow_response_zeroExtend (i j k : Fin 7)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K)
    (hx : twoCorrectedWindows G hG z i j k *ᵥ x = 0) :
    let S := disjointExterior G z hG {i, j, k}
    let R := remainingExterior G hG z i j k
    correctedExterior G z *ᵥ zeroExtend S x = zeroExtend R (correctedExteriorOn G z R S *ᵥ x) := by
  dsimp only
  let R := remainingExterior G hG z i j k
  rw [mulVec_zeroExtend]
  have hRows := (fromRows_mulVec_zero_iff _ _ _).mp hx
  funext w
  by_cases hw : w ∈ R
  · exact (zeroExtend_apply_coe R
      (correctedExteriorOn G z R (disjointExterior G z hG {i, j, k}) *ᵥ x) ⟨w, hw⟩).symm
  · rw [zeroExtend_apply_of_notMem _ _ hw]
    have hUnion : w ∈ disjointExterior G z hG {i, j} ∪ disjointExterior G z hG {i, k} := by
      by_contra hn
      exact hw (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    rcases mem_union.mp hUnion with h₁ | h₂
    · exact congrFun hRows.1 ⟨w, h₁⟩
    · exact congrFun hRows.2 ⟨w, h₂⟩

/-- On the balanced kernel, the remaining response is orthogonal to
the labels and to every remaining graph column. -/
private theorem twoWindowResidualGram_on_kernel (i j k : Fin 7)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K)
    (hx : x ∈ balancedTwoWindowKernel G hG z i j k) :
    let S := disjointExterior G z hG {i, j, k}
    let R := remainingExterior G hG z i j k
    let E := correctedExteriorOn G z R S
    remainingProjection G hG z i j k *ᵥ (E *ᵥ x) = E *ᵥ x ∧
      twoWindowResidualGram G hG z i j k *ᵥ x = 0 := by
  intro S R
  dsimp only
  let B := remainingIncidence G hG z i j k
  let N := remainingLabelGram G hG z i j k
  let E := correctedExteriorOn G z R S
  let P := remainingProjection G hG z i j k
  let D := correctedExterior G z
  let x₀ := zeroExtend S x
  have hBal : x₀ ∈ balancedExterior G z := (commonColumn_balanced_zeroExtend_iff G hG z i j k x).mpr
    (LinearMap.mem_ker.mp hx.2)
  have hSupport : D *ᵥ x₀ = zeroExtend R (E *ᵥ x) :=
    twoWindow_response_zeroExtend G hG z i j k x (LinearMap.mem_ker.mp hx.1)
  have hBx : fanIncidence G z *ᵥ x₀ = 0 := LinearMap.mem_ker.mp hBal
  have hBy : fanIncidence G z *ᵥ (D *ᵥ x₀) = 0 := by
    funext a
    rw [fanIncidence_correctedExterior_apply G z hG x₀ a, hBx]
    simp
  have hBResidual : B *ᵥ (E *ᵥ x) = 0 := by
    rw [hSupport, mulVec_zeroExtend] at hBy
    exact hBy
  have hFixed : P *ᵥ (E *ᵥ x) = E *ᵥ x := by
    change (1 - Bᵀ * (N⁻¹ * B)) *ᵥ (E *ᵥ x) = _
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hBResidual,
      mulVec_zero, mulVec_zero, sub_zero]
  have hSum := sum_eq_zero_of_balanced G z hG x₀ hBal
  have hConst : (of (fun (_ _ : Outer G z) => (1 : K))) *ᵥ x₀ = 0 := by
    funext a
    simpa only [mulVec, dotProduct, of_apply, one_mul, Pi.zero_apply] using hSum
  have hDy : D *ᵥ (D *ᵥ x₀) = 0 := by
    rw [mulVec_mulVec, show D * D = -((fanIncidence G z)ᵀ * fanIncidence G z) -
      of (fun _ _ => 1) from correctedExterior_mul_self G z hG, sub_mulVec, neg_mulVec,
      ← mulVec_mulVec, hBx, mulVec_zero, neg_zero, hConst, sub_zero]
  have hETrans : Eᵀ = correctedExteriorOn G z S R := by
    simp only [E, correctedExteriorOn, transpose_submatrix, correctedExterior_transpose]
  refine ⟨hFixed, ?_⟩
  rw [twoWindowResidualGram_eq G hG z, ← mulVec_mulVec, ← mulVec_mulVec, hFixed, hETrans]
  rw [hSupport, mulVec_zeroExtend] at hDy
  funext w
  exact congrFun hDy w.val

/-- Each independent remaining response on the balanced kernel costs
two ranks in the fourteen-dimensional space orthogonal to the labels. -/
theorem twoWindowResidualGram_rank_add_remaining_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let S := disjointExterior G z hG {i, j, k}
    let R := remainingExterior G hG z i j k
    let E := correctedExteriorOn G z R S
    (twoWindowResidualGram G hG z i j k).rank +
      2 * finrank K (E.mulVecLin.domRestrict (balancedTwoWindowKernel G hG z i j k)).range ≤ 14 := by
  intro S R E
  let P := remainingProjection G hG z i j k
  let A := twoWindowResidualGram G hG z i j k
  let L := balancedTwoWindowKernel G hG z i j k
  have hCompression : A = Eᵀ * (P * E) := twoWindowResidualGram_eq G hG z i j k
  have h := symmetric_compression_rank_with_kernel_failures P
    (remainingProjection_transpose G hG z i j k) E
  dsimp only at h
  rw [← hCompression] at h
  change A.rank + 2 * finrank K ((P * E).mulVecLin.domRestrict A.mulVecLin.ker).range ≤ P.rank at h
  have hRange : (E.mulVecLin.domRestrict L).range ≤
      ((P * E).mulVecLin.domRestrict A.mulVecLin.ker).range := by
    rintro y ⟨x, rfl⟩
    obtain ⟨hFixed, hZero⟩ := twoWindowResidualGram_on_kernel G hG z i j k x.val x.property
    refine ⟨⟨x.val, LinearMap.mem_ker.mpr hZero⟩, ?_⟩
    change (P * E) *ᵥ x.val = E *ᵥ x.val
    rw [← mulVec_mulVec, hFixed]
  have hFinrank : finrank K (E.mulVecLin.domRestrict L).range ≤
      finrank K ((P * E).mulVecLin.domRestrict A.mulVecLin.ker).range := Submodule.finrank_mono hRange
  have hP := remainingProjection_rank_le G hG z i j k hij hik hjk
  change P.rank ≤ 14 at hP
  change A.rank + 2 * finrank K (E.mulVecLin.domRestrict L).range ≤ 14
  omega

private theorem remaining_response_rank_eq_cross_add_opposite (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let R := remainingExterior G hG z i j k
    let C := threeCorrectedWindows G hG z i j k
    let E := correctedExteriorOn G z R S
    let L := balancedTwoWindowKernel G hG z i j k
    let d := finrank K ((crossAdjacencyDifferences G hG z i j k).mulVecLin.domRestrict L).range
    let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
    finrank K (E.mulVecLin.domRestrict L).range = d + q := by
  intro I S R
  dsimp only
  let C₂ := twoCorrectedWindows G hG z i j k
  let B := selectedFanIncidence G hG z (univ \ I) S
  let F := fromRows C₂ B
  let E := correctedExteriorOn G z R S
  let D := correctedExterior G z
  let Dcols := D.submatrix id (Subtype.val : S → Outer G z)
  let L := balancedTwoWindowKernel G hG z i j k
  have hF : F.mulVecLin.ker = C₂.mulVecLin.ker ⊓ B.mulVecLin.ker := by
    ext x
    simp only [F, LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_inf, fromRows_mulVec_zero_iff]
  have hKer : Dcols.mulVecLin.ker = F.mulVecLin.ker ⊓ E.mulVecLin.ker := by
    ext x
    rw [hF]
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
    change Dcols *ᵥ x = 0 ↔ (C₂ *ᵥ x = 0 ∧ B *ᵥ x = 0) ∧ E *ᵥ x = 0
    constructor
    · intro hx
      have hD : D *ᵥ zeroExtend S x = 0 := (mulVec_zeroExtend D S x).trans hx
      have hB := (commonColumn_balanced_zeroExtend_iff G hG z i j k x).mp
        (((correctedExterior_mulVec_eq_zero_iff G z hG _).mp hD).1)
      have hRow (W : Finset (Outer G z)) : correctedExteriorOn G z W S *ᵥ x = 0 :=
        funext fun w => congrFun hx w.val
      have hC₂ : C₂ *ᵥ x = 0 := (fromRows_mulVec_zero_iff _ _ _).mpr ⟨hRow _, hRow _⟩
      exact ⟨⟨hC₂, hB⟩, hRow R⟩
    · rintro ⟨⟨hC₂, _⟩, hE⟩
      rw [← mulVec_zeroExtend D S, twoWindow_response_zeroExtend G hG z i j k x hC₂, hE]
      simp [zeroExtend]
  have hE := rank_add_restricted_range_eq F E Dcols hKer
  rw [show F.mulVecLin.ker = L from hF] at hE
  have hLabels := rank_add_restricted_range_eq C₂ B F hF
  have hThree := threeCorrectedWindows_rank_from_two_and_cross G hG z i j k hij hik hjk
  have hOpp := threeCorrectedWindows_rank_add_opposite G hG z i j k hij hik hjk
  let C := threeCorrectedWindows G hG z i j k
  let d := finrank K ((crossAdjacencyDifferences G hG z i j k).mulVecLin.domRestrict L).range
  let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
  change C₂.rank + finrank K (B.mulVecLin.domRestrict C₂.mulVecLin.ker).range + d = C.rank at hThree
  change C.rank + q = Dcols.rank at hOpp
  change finrank K (E.mulVecLin.domRestrict L).range = d + q
  omega

/-- Rank of the visible residual Gram limits the independent cross and
opposite conditions together. In particular, rank at least thirteen
forces both increases in rank to vanish. -/
theorem twoWindowResidualGram_rank_add_cross_and_opposite_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let C := threeCorrectedWindows G hG z i j k
    let L := balancedTwoWindowKernel G hG z i j k
    let d := finrank K ((crossAdjacencyDifferences G hG z i j k).mulVecLin.domRestrict L).range
    let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
    (twoWindowResidualGram G hG z i j k).rank + 2 * (d + q) ≤ 14 := by
  dsimp only
  have h := twoWindowResidualGram_rank_add_remaining_le G hG z i j k hij hik hjk
  dsimp only at h
  rw [remaining_response_rank_eq_cross_add_opposite G hG z i j k hij hik hjk] at h
  exact h

end

end FloodAsymmetryRemainingGram

end

section

/-!
# The common Gram on the twelve opposite rows

On the rows omitted by two windows, the kernel of the label
incidence splits into the opposite label kernel and eight paired
differences. The same opposite Gram is recovered for each of the
three choices of the common group.
-/

namespace FloodAsymmetryOppositeGram

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift
open FloodAsymmetryExteriorOperator FloodAsymmetryRootFrame FloodAsymmetryFiberCover
open FloodAsymmetryThreeTriangles FloodAsymmetryOppositeCut FloodAsymmetryBalancedWindows
open FloodAsymmetryTwoWindows FloodAsymmetryRemainingGram
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

abbrev oppositeRows (I : Finset (Fin 7)) :=
  disjointExterior G z hG (univ \ I)

private def oppositeInRemaining (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q : oppositeRows G hG z {i, j, k}) : remainingExterior G hG z i j k := by
  let I : Finset (Fin 7) := {i, j, k}
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hQ : labelGroups G z hG q.val ⊆ I := groups_subset_of_mem_opposite G hG z I q.property
  have hDis (J : Finset (Fin 7)) (hJ : J.card = 2) (hJI : J ⊆ I)
      (hW : q.val ∈ disjointExterior G z hG J) : False := by
    have hTag : labelGroups G z hG q.val ⊆ I \ J := fun a ha =>
      mem_sdiff.mpr ⟨hQ ha, fun he => disjoint_left.mp (mem_filter.mp hW).2 ha he⟩
    have hCount := Finset.card_le_card hTag
    rw [card_labelGroups G z hG q.val, Finset.card_sdiff_of_subset hJI, hI, hJ] at hCount
    exact (by decide : ¬(2 ≤ 3 - 2)) hCount
  refine ⟨q.val, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  intro hUnion
  rcases mem_union.mp hUnion with h₁ | h₂
  · exact hDis {i, j} (Finset.card_pair hij) (by simp [I, Finset.insert_subset_iff]) h₁
  · exact hDis {i, k} (Finset.card_pair hik) (by simp [I, Finset.insert_subset_iff]) h₂

private theorem crossVertex_has_common_group (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) :
    i ∈ labelGroups G z hG (crossVertex G hG z i j k a e) := by
  rw [labelGroups_crossVertex]
  simp

private def crossInRemaining (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) :
    remainingExterior G hG z i j k :=
  ⟨crossVertex G hG z i j k a e, mem_sdiff.mpr ⟨mem_univ _, by
    intro hUnion
    have hi := crossVertex_has_common_group G hG z i j k a e
    rcases mem_union.mp hUnion with h₁ | h₂
    · exact disjoint_left.mp (mem_filter.mp h₁).2 hi (by simp)
    · exact disjoint_left.mp (mem_filter.mp h₂).2 hi (by simp)⟩⟩

private theorem crossVertex_not_opposite (i j k : Fin 7) (a : CommonLabels i j k) (e : Bool) :
    crossVertex G hG z i j k a e ∉ oppositeRows G hG z {i, j, k} := by
  intro h
  have hGroup := groups_subset_of_mem_opposite G hG z {i, j, k} h
  have ha : a.1.val ∈ labelGroups G z hG (crossVertex G hG z i j k a e) := by
    rw [labelGroups_crossVertex]
    simp
  exact (mem_sdiff.mp a.1.property).2 (hGroup ha)

private theorem crossVertex_injective (i j k : Fin 7) :
    Function.Injective (fun b : CommonLabels i j k × Bool =>
      crossVertex G hG z i j k b.1 b.2) := by
  rintro ⟨a, e⟩ ⟨b, f⟩ hh
  let J : Finset (Fin 7) := univ \ {i, j, k}
  have hA (c : CommonLabels i j k) (s : Bool) :
      fanCoords G hG z (i, s) ≠ selectedLabel G hG z J c := by
    intro h
    have he := congrArg (fanGroup G z hG) h
    rw [fanGroup_coords, fanGroup_selectedLabel] at he
    exact (commonLabel_ne i j k c).1 he.symm
  have he := congrArg (fun w : Outer G z => labelsAt G z w.val) hh
  rw [labelsAt_crossVertex, labelsAt_crossVertex] at he
  change ({fanCoords G hG z (i, e), selectedLabel G hG z J a} : Finset (Fan G z)) =
      {fanCoords G hG z (i, f), selectedLabel G hG z J b} at he
  have hFirst : fanCoords G hG z (i, e) = fanCoords G hG z (i, f) := by
    have hMem : fanCoords G hG z (i, e) ∈
        ({fanCoords G hG z (i, f), selectedLabel G hG z J b} : Finset (Fan G z)) := by
      rw [← he]
      simp
    exact (mem_insert.mp hMem).resolve_right (fun h => hA b e (mem_singleton.mp h))
  have hSecond : selectedLabel G hG z J a = selectedLabel G hG z J b := by
    have hMem : selectedLabel G hG z J a ∈
        ({fanCoords G hG z (i, f), selectedLabel G hG z J b} : Finset (Fan G z)) := by
      rw [← he]
      simp
    exact mem_singleton.mp ((mem_insert.mp hMem).resolve_left (Ne.symm (hA a f)))
  exact Prod.ext (selectedLabel_injective G hG z J hSecond)
    (congrArg (fun p : Fin 7 × Bool => p.2) ((fanCoords G hG z).injective hFirst))

set_option maxHeartbeats 800000 in
private def remainingRowsEquiv (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (↥(oppositeRows G hG z {i, j, k}) ⊕ (CommonLabels i j k × Bool)) ≃ remainingExterior G hG z i j k := by
  let R := remainingExterior G hG z i j k
  let Q := oppositeRows G hG z {i, j, k}
  let incl := oppositeInRemaining G hG z i j k hij hik hjk
  let cross := fun p : CommonLabels i j k × Bool => crossInRemaining G hG z i j k p.1 p.2
  let f := Sum.elim incl cross
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro a b hab
    cases a with
    | inl q =>
      cases b with
      | inl r =>
        have he : q.val = r.val := congrArg (fun w : R => w.val) hab
        exact congrArg Sum.inl (Subtype.ext he)
      | inr p =>
        have he : q.val = crossVertex G hG z i j k p.1 p.2 := congrArg (fun w : R => w.val) hab
        exact False.elim (crossVertex_not_opposite G hG z i j k p.1 p.2 (he ▸ q.property))
    | inr p =>
      cases b with
      | inl q =>
        have he : crossVertex G hG z i j k p.1 p.2 = q.val := congrArg (fun w : R => w.val) hab
        exact False.elim (crossVertex_not_opposite G hG z i j k p.1 p.2 (he.symm ▸ q.property))
      | inr r =>
        have he : crossVertex G hG z i j k p.1 p.2 = crossVertex G hG z i j k r.1 r.2 :=
          congrArg (fun w : R => w.val) hab
        exact congrArg Sum.inr (crossVertex_injective G hG z i j k he)
  · have hQ : Fintype.card (↥Q) = 12 := by
      rw [Fintype.card_coe]
      exact card_three_triangle_opposite G hG z i j k hij hik hjk
    have hR : Fintype.card (↥R) = 28 := by
      rw [Fintype.card_coe]
      exact card_two_windows_remaining G hG z i j k hij hik hjk
    change Fintype.card (↥Q ⊕ (CommonLabels i j k × Bool)) = Fintype.card (↥R)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      card_commonLabels i j k hij hik hjk, hQ, hR]

private theorem sum_remaining_rows (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : remainingExterior G hG z i j k → K) :
    (∑ w, f w) =
      (∑ q, f (oppositeInRemaining G hG z i j k hij hik hjk q)) +
        ∑ p : CommonLabels i j k × Bool, f (crossInRemaining G hG z i j k p.1 p.2) := by
  rw [← Equiv.sum_comp (remainingRowsEquiv G hG z i j k hij hik hjk) f,
    Fintype.sum_sum_type]
  rfl

private def oppositePart (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : remainingExterior G hG z i j k → K) : ↥(oppositeRows G hG z {i, j, k}) → K :=
  x ∘ oppositeInRemaining G hG z i j k hij hik hjk

private def crossDifferences (i j k : Fin 7) (x : remainingExterior G hG z i j k → K) :
    CommonLabels i j k → K :=
  fun a => x (crossInRemaining G hG z i j k a false) - x (crossInRemaining G hG z i j k a true)

private theorem remaining_cross_pair_sum (i j k : Fin 7) (hjk : j ≠ k)
    (x : remainingExterior G hG z i j k → K) (a : CommonLabels i j k) :
    (remainingIncidence G hG z i j k *ᵥ x) (selectedLabel G hG z (univ \ {i, j, k}) a) =
      x (crossInRemaining G hG z i j k a false) + x (crossInRemaining G hG z i j k a true) := by
  let R := remainingExterior G hG z i j k
  have h₁ (w : Outer G z) (hw : w ∈ disjointExterior G z hG {i, j}) : zeroExtend R x w = 0 :=
    zeroExtend_apply_of_notMem R x (fun h => (mem_sdiff.mp h).2 (mem_union_left _ hw))
  have h₂ (w : Outer G z) (hw : w ∈ disjointExterior G z hG {i, k}) : zeroExtend R x w = 0 :=
    zeroExtend_apply_of_notMem R x (fun h => (mem_sdiff.mp h).2 (mem_union_right _ hw))
  have hSum := commonLabel_sum_of_twoWindow_support G hG z i j k hjk a (zeroExtend R x) h₁ h₂
  rw [mulVec_zeroExtend] at hSum
  rw [← zeroExtend_apply_coe R x (crossInRemaining G hG z i j k a false),
    ← zeroExtend_apply_coe R x (crossInRemaining G hG z i j k a true)]
  exact hSum

private theorem balanced_cross_pair_sum (i j k : Fin 7) (hjk : j ≠ k)
    (x : remainingExterior G hG z i j k → K)
    (hx : remainingIncidence G hG z i j k *ᵥ x = 0) (a : CommonLabels i j k) :
    x (crossInRemaining G hG z i j k a false) + x (crossInRemaining G hG z i j k a true) = 0 := by
  have hSum := remaining_cross_pair_sum G hG z i j k hjk x a
  rw [hx, Pi.zero_apply] at hSum
  exact hSum.symm

/-- The projection on the twelve rows orthogonal to their six label rows. -/
def oppositeProjection (I : Finset (Fin 7)) : Matrix (↥(oppositeRows G hG z I)) (↥(oppositeRows G hG z I)) K :=
  labelKernelProjection (selectedFanIncidence G hG z I (oppositeRows G hG z I))

theorem oppositeLabelGram_isUnit (I : Finset (Fin 7)) (hI : I.card = 3) :
    let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
    IsUnit (B * Bᵀ).det := by
  dsimp only
  rw [oppositeIncidence_gram_det G hG z I hI]
  exact isUnit_iff_ne_zero.mpr (by decide)

private theorem selectedIncidence_cross (i j k : Fin 7)
    (p : (↥({i, j, k} : Finset (Fin 7))) × Bool) (a : CommonLabels i j k) (e : Bool) :
    let u : ↥({i, j, k} : Finset (Fin 7)) := ⟨i, by simp⟩
    remainingIncidence G hG z i j k (selectedLabel G hG z {i, j, k} p)
        (crossInRemaining G hG z i j k a e) = if p = (u, e) then 1 else 0 := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let u : I := ⟨i, by simp [I]⟩
  have hAway : selectedLabel G hG z I p ≠ selectedLabel G hG z (univ \ I) a := by
    intro he
    have h := congrArg (fanGroup G z hG) he
    simp only [fanGroup_selectedLabel] at h
    exact (mem_sdiff.mp a.1.property).2 (h ▸ p.1.property)
  change fanIncidence G z (selectedLabel G hG z I p) (crossVertex G hG z i j k a e) = _
  rw [fanIncidence_entry, labelsAt_crossVertex]
  change (if selectedLabel G hG z I p ∈
    ({selectedLabel G hG z I (u, e), selectedLabel G hG z (univ \ I) a} : Finset (Fan G z))
    then (1 : K) else 0) = if p = (u, e) then 1 else 0
  have hMem : selectedLabel G hG z I p ∈
      ({selectedLabel G hG z I (u, e), selectedLabel G hG z (univ \ I) a} : Finset (Fan G z)) ↔
      p = (u, e) := by
    rw [mem_insert]
    have hNot : selectedLabel G hG z I p ∉ {selectedLabel G hG z (univ \ I) a} :=
      fun h => hAway (mem_singleton.mp h)
    simp only [hNot, or_false, (selectedLabel_injective G hG z I).eq_iff]
  simp only [hMem]

/-- The individual corrected entries on the sixteen extra rows of the
third window, recovered from their label sums and paired differences. -/
def crossValuesFromTwoWindows (i j k : Fin 7) :
    Matrix (CommonLabels i j k × Bool) (↥(disjointExterior G z hG {i, j, k})) K :=
  let T := twoWindowRemainingIncidence G hG z i j k
  let Δ := crossAdjacencyDifferences G hG z i j k
  of fun p w => 4 * (T (selectedLabel G hG z (univ \ {i, j, k}) p.1) w +
    if p.2 then -Δ p.1 w else Δ p.1 w)

set_option maxHeartbeats 800000 in
theorem crossValuesFromTwoWindows_eq (i j k : Fin 7) (hjk : j ≠ k)
    (a : CommonLabels i j k) (e : Bool) (w : ↥(disjointExterior G z hG {i, j, k})) :
    crossValuesFromTwoWindows G hG z i j k (a, e) w =
      correctedExterior G z (crossVertex G hG z i j k a e) w.val := by
  let S := disjointExterior G z hG {i, j, k}
  let R := remainingExterior G hG z i j k
  let E := correctedExteriorOn G z R S
  let B := remainingIncidence G hG z i j k
  let T := twoWindowRemainingIncidence G hG z i j k
  let Δ := crossAdjacencyDifferences G hG z i j k
  let u := E (crossInRemaining G hG z i j k a false) w
  let v := E (crossInRemaining G hG z i j k a true) w
  let b := selectedLabel G hG z (univ \ {i, j, k}) a
  have hTE : T = B * E := twoWindowRemainingIncidence_eq G hG z i j k
  have hSum := remaining_cross_pair_sum G hG z i j k hjk (E.col w) a
  change (B *ᵥ E.col w) b = u + v at hSum
  have hS : T b w = u + v := by
    rw [hTE]
    exact hSum
  have hDiff := crossAdjacencyDifferences_mulVec G hG z i j k (Pi.single w 1) a
  dsimp only at hDiff
  rw [mulVec_single_one, mulVec_single_one] at hDiff
  have hD : Δ a w = u - v := hDiff
  cases e with
  | false =>
    change 4 * (T b w + Δ a w) = u
    rw [hS, hD]
    calc
      _ = (4 * 2) * u := by ring
      _ = u := by rw [show (4 * 2 : K) = 1 by decide, one_mul]
  | true =>
    change 4 * (T b w + -Δ a w) = v
    rw [hS, hD]
    calc
      _ = (4 * 2) * v := by ring
      _ = v := by rw [show (4 * 2 : K) = 1 by decide, one_mul]

/-- The six opposite label sums computed from the same data as the opposite Gram. -/
def oppositeLabelSumsFromTwoWindows (i j k : Fin 7) :
    Matrix ((↥({i, j, k} : Finset (Fin 7))) × Bool) (↥(disjointExterior G z hG {i, j, k})) K :=
  let I : Finset (Fin 7) := {i, j, k}
  let u : I := ⟨i, by simp [I]⟩
  let T := twoWindowRemainingIncidence G hG z i j k
  let X : Matrix (I × Bool) (CommonLabels i j k × Bool) K :=
    of fun p a => if p = (u, a.2) then 1 else 0
  T.submatrix (selectedLabel G hG z I) id - X * crossValuesFromTwoWindows G hG z i j k

set_option maxHeartbeats 1000000 in
theorem oppositeLabelSumsFromTwoWindows_eq (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let B := selectedFanIncidence G hG z I Q
    oppositeLabelSumsFromTwoWindows G hG z i j k = B * correctedExteriorOn G z Q S := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let u : I := ⟨i, by simp [I]⟩
  let S := disjointExterior G z hG I
  let R := remainingExterior G hG z i j k
  let Q := oppositeRows G hG z I
  let B := remainingIncidence G hG z i j k
  let B_Q := selectedFanIncidence G hG z I Q
  let E := correctedExteriorOn G z R S
  let E_Q := correctedExteriorOn G z Q S
  let T := twoWindowRemainingIncidence G hG z i j k
  let X : Matrix (I × Bool) (CommonLabels i j k × Bool) K :=
    of fun p a => if p = (u, a.2) then 1 else 0
  let C := crossValuesFromTwoWindows G hG z i j k
  have hTE : T = B * E := twoWindowRemainingIncidence_eq G hG z i j k
  change T.submatrix (selectedLabel G hG z I) id - X * C = B_Q * E_Q
  ext p w
  change T (selectedLabel G hG z I p) w - (X * C) p w = (B_Q * E_Q) p w
  rw [hTE, Matrix.mul_apply, sum_remaining_rows G hG z i j k hij hik hjk]
  change (B_Q * E_Q) p w + _ - (X * C) p w = _
  have hCross : (∑ a : CommonLabels i j k × Bool,
      B (selectedLabel G hG z I p) (crossInRemaining G hG z i j k a.1 a.2) *
        E (crossInRemaining G hG z i j k a.1 a.2) w) = (X * C) p w := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    change _ = (if p = (u, a.2) then 1 else 0) * C a w
    rw [show B (selectedLabel G hG z I p) (crossInRemaining G hG z i j k a.1 a.2) =
      (if p = (u, a.2) then 1 else 0) from selectedIncidence_cross G hG z i j k p a.1 a.2]
    exact congrArg (fun x : K => (if p = (u, a.2) then 1 else 0) * x)
      (crossValuesFromTwoWindows_eq G hG z i j k hjk a.1 a.2 w).symm
  rw [hCross, add_sub_cancel_right]

set_option maxHeartbeats 800000 in
private theorem balanced_oppositePart_labels (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : remainingExterior G hG z i j k → K)
    (hx : remainingIncidence G hG z i j k *ᵥ x = 0) :
    let I : Finset (Fin 7) := {i, j, k}
    let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
    let u : I := ⟨i, by simp [I]⟩
    let s := ∑ a : CommonLabels i j k, x (crossInRemaining G hG z i j k a false)
    B *ᵥ oppositePart G hG z i j k hij hik hjk x =
      (-s) • ((Pi.single (u, false) 1 - Pi.single (u, true) 1) : I × Bool → K) := by
  intro I B u
  dsimp only
  let t (a : CommonLabels i j k) := x (crossInRemaining G hG z i j k a false)
  let s := ∑ a, t a
  have hNeg (a : CommonLabels i j k) :
      x (crossInRemaining G hG z i j k a true) = -t a := by
    have h := balanced_cross_pair_sum G hG z i j k hjk x hx a
    change t a + x (crossInRemaining G hG z i j k a true) = 0 at h
    linear_combination h
  funext p
  have hRow := congrFun hx (selectedLabel G hG z I p)
  change (∑ w, remainingIncidence G hG z i j k (selectedLabel G hG z I p) w * x w) = 0 at hRow
  rw [sum_remaining_rows G hG z i j k hij hik hjk] at hRow
  change (B *ᵥ oppositePart G hG z i j k hij hik hjk x) p +
    (∑ v : CommonLabels i j k × Bool, remainingIncidence G hG z i j k (selectedLabel G hG z I p)
      (crossInRemaining G hG z i j k v.1 v.2) * x (crossInRemaining G hG z i j k v.1 v.2)) = 0 at hRow
  have hEntry (a : CommonLabels i j k) (e : Bool) :
      remainingIncidence G hG z i j k (selectedLabel G hG z I p)
        (crossInRemaining G hG z i j k a e) = if p = (u, e) then 1 else 0 :=
    selectedIncidence_cross G hG z i j k p a e
  simp only [hEntry] at hRow
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool] at hRow
  obtain ⟨g, e⟩ := p
  change (B *ᵥ oppositePart G hG z i j k hij hik hjk x) (g, e) =
    ((-s) • ((Pi.single (u, false) 1 - Pi.single (u, true) 1) : I × Bool → K)) (g, e)
  by_cases hg : g = u
  · subst g
    cases e with
    | false =>
      simp only [if_true, if_neg (show (u, false) ≠ (u, true) by simp),
        zero_mul, one_mul, sum_const_zero, zero_add] at hRow
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne
        (show (u, false) ≠ (u, true) by simp), sub_zero, mul_one]
      change _ + s = 0 at hRow
      linear_combination hRow
    | true =>
      simp only [if_true, if_neg (show (u, true) ≠ (u, false) by simp),
        zero_mul, one_mul, sum_const_zero, add_zero, hNeg, Finset.sum_neg_distrib] at hRow
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne
        (show (u, true) ≠ (u, false) by simp), zero_sub, mul_neg, mul_one, neg_neg]
      change _ + -s = 0 at hRow
      linear_combination hRow
  · have hne (b : Bool) : (g, e) ≠ (u, b) := fun h => hg (congrArg Prod.fst h)
    simp only [if_neg (hne true), if_neg (hne false), zero_mul, add_zero, sum_const_zero] at hRow
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_of_ne (hne false),
      Pi.single_eq_of_ne (hne true), sub_zero, mul_zero] using hRow

/-- The form on the differences, after correcting the opposite label sums. -/
def crossDifferenceForm (i j k : Fin 7) : Matrix (CommonLabels i j k) (CommonLabels i j k) K :=
  (4 : K) • 1 + of (fun _ _ => 1)

set_option maxHeartbeats 800000 in
private theorem balanced_remaining_dot (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y : remainingExterior G hG z i j k → K)
    (hx : remainingIncidence G hG z i j k *ᵥ x = 0)
    (hy : remainingIncidence G hG z i j k *ᵥ y = 0) :
    let I : Finset (Fin 7) := {i, j, k}
    let P := oppositeProjection G hG z I
    x ⬝ᵥ y =
      (P *ᵥ oppositePart G hG z i j k hij hik hjk x) ⬝ᵥ
        (P *ᵥ oppositePart G hG z i j k hij hik hjk y) +
        crossDifferences G hG z i j k x ⬝ᵥ (crossDifferenceForm i j k *ᵥ crossDifferences G hG z i j k y) := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
  let N := B * Bᵀ
  let P := oppositeProjection G hG z I
  let u : I := ⟨i, by simp [I]⟩
  let v : I × Bool → K := Pi.single (u, false) 1 - Pi.single (u, true) 1
  let t (w : remainingExterior G hG z i j k → K) (a : CommonLabels i j k) :=
    w (crossInRemaining G hG z i j k a false)
  let s (w : remainingExterior G hG z i j k → K) := ∑ a, t w a
  let xQ := oppositePart G hG z i j k hij hik hjk x
  let yQ := oppositePart G hG z i j k hij hik hjk y
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hN : IsUnit N.det := oppositeLabelGram_isUnit G hG z I hI
  have hX : B *ᵥ xQ = (-s x) • v := balanced_oppositePart_labels G hG z i j k hij hik hjk x hx
  have hY : B *ᵥ yQ = (-s y) • v := balanced_oppositePart_labels G hG z i j k hij hik hjk y hy
  have hSignal : N *ᵥ v = (4 : K) • v := oppositeIncidence_gram_pair_signal G hG z I hI u
  have hDouble : N *ᵥ ((2 : K) • v) = v := by
    rw [mulVec_smul, hSignal, smul_smul, show (2 : K) * 4 = 1 by decide, one_smul]
  have hInv : N⁻¹ *ᵥ v = (2 : K) • v := by
    conv_lhs => rw [← hDouble, mulVec_mulVec, nonsing_inv_mul N hN, one_mulVec]
  have hVV : v ⬝ᵥ v = 2 := by
    simp [v]
    decide
  have hPart : xQ ⬝ᵥ yQ = (P *ᵥ xQ) ⬝ᵥ (P *ᵥ yQ) + 4 * s x * s y := by
    have h := labelKernelProjection_dot B hN xQ yQ
    change xQ ⬝ᵥ yQ = (P *ᵥ xQ) ⬝ᵥ (P *ᵥ yQ) + (B *ᵥ xQ) ⬝ᵥ (N⁻¹ *ᵥ (B *ᵥ yQ)) at h
    rw [hX, hY, mulVec_smul, hInv, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, hVV] at h
    simp only [smul_eq_mul, neg_mul, mul_neg, neg_neg] at h
    linear_combination h
  have hNeg (w : remainingExterior G hG z i j k → K)
      (hw : remainingIncidence G hG z i j k *ᵥ w = 0) (a : CommonLabels i j k) :
      w (crossInRemaining G hG z i j k a true) = -t w a := by
    have h := balanced_cross_pair_sum G hG z i j k hjk w hw a
    change t w a + w (crossInRemaining G hG z i j k a true) = 0 at h
    linear_combination h
  have hDelta (w : remainingExterior G hG z i j k → K)
      (hw : remainingIncidence G hG z i j k *ᵥ w = 0) :
      crossDifferences G hG z i j k w = (2 : K) • t w := by
    funext a
    change t w a - w (crossInRemaining G hG z i j k a true) = 2 * t w a
    rw [hNeg w hw, sub_neg_eq_add, two_mul]
  have hCross : (∑ p : CommonLabels i j k × Bool,
      x (crossInRemaining G hG z i j k p.1 p.2) * y (crossInRemaining G hG z i j k p.1 p.2)) =
        2 * (t x ⬝ᵥ t y) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hNeg x hx, hNeg y hy, neg_mul_neg]
    change (∑ a, (t x a * t y a + t x a * t y a)) = _
    simp only [← two_mul, ← Finset.mul_sum, dotProduct]
  have hForm : crossDifferences G hG z i j k x ⬝ᵥ
      (crossDifferenceForm i j k *ᵥ crossDifferences G hG z i j k y) =
        2 * (t x ⬝ᵥ t y) + 4 * s x * s y := by
    have hOnes : (of (fun (_ _ : CommonLabels i j k) => (1 : K))) *ᵥ t y =
        Function.const _ (s y) := by
      funext a
      simp [mulVec, dotProduct, s]
    have hRow : t x ⬝ᵥ (crossDifferenceForm i j k *ᵥ t y) =
        4 * (t x ⬝ᵥ t y) + s x * s y := by
      rw [crossDifferenceForm, add_mulVec, smul_mulVec, one_mulVec, hOnes,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, s, ← Finset.sum_mul]
    rw [hDelta x hx, hDelta y hy, mulVec_smul, smul_dotProduct, dotProduct_smul, hRow]
    change 2 * (2 * (4 * (t x ⬝ᵥ t y) + s x * s y)) = _
    calc
      _ = (2 * 2 * 4) * (t x ⬝ᵥ t y) + 4 * s x * s y := by ring
      _ = _ := by rw [show (2 * 2 * 4 : K) = 2 by decide]
  have hSplit : x ⬝ᵥ y = xQ ⬝ᵥ yQ + 2 * (t x ⬝ᵥ t y) := by
    unfold dotProduct
    rw [sum_remaining_rows G hG z i j k hij hik hjk]
    exact congrArg (fun n => xQ ⬝ᵥ yQ + n) hCross
  rw [hSplit, hPart, hForm]
  change (P *ᵥ xQ) ⬝ᵥ (P *ᵥ yQ) + 4 * s x * s y + 2 * (t x ⬝ᵥ t y) =
    (P *ᵥ xQ) ⬝ᵥ (P *ᵥ yQ) + (2 * (t x ⬝ᵥ t y) + 4 * s x * s y)
  ring

set_option maxHeartbeats 800000 in
private theorem projected_response_parts (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let R := remainingExterior G hG z i j k
    let Q := oppositeRows G hG z I
    let y := remainingProjection G hG z i j k *ᵥ (correctedExteriorOn G z R S *ᵥ x)
    crossDifferences G hG z i j k y = crossAdjacencyDifferences G hG z i j k *ᵥ x ∧
      oppositeProjection G hG z I *ᵥ oppositePart G hG z i j k hij hik hjk y =
        oppositeProjection G hG z I *ᵥ (correctedExteriorOn G z Q S *ᵥ x) := by
  intro I S R Q
  dsimp only
  let B := remainingIncidence G hG z i j k
  let N := remainingLabelGram G hG z i j k
  let E := correctedExteriorOn G z R S
  let E_Q := correctedExteriorOn G z Q S
  let B_Q := selectedFanIncidence G hG z I Q
  let P_Q := oppositeProjection G hG z I
  let d := E *ᵥ x
  let b := B *ᵥ d
  let v := N⁻¹ *ᵥ b
  let y := remainingProjection G hG z i j k *ᵥ d
  have hN : IsUnit N.det := remainingLabelGram_det_isUnit G hG z i j k hij hik hjk
  have hT : twoWindowRemainingIncidence G hG z i j k = B * E :=
    twoWindowRemainingIncidence_eq G hG z i j k
  have hZero (e : Bool) : b (fanCoords G hG z (i, e)) = 0 := by
    change (B *ᵥ (E *ᵥ x)) (fanCoords G hG z (i, e)) = 0
    rw [mulVec_mulVec, ← hT]
    simp only [mulVec, dotProduct, twoWindowRemainingIncidence_zero_at_common_pair,
      zero_mul, sum_const_zero]
  have hNv : N *ᵥ v = b := by
    rw [show v = N⁻¹ *ᵥ b from rfl, mulVec_mulVec, mul_nonsing_inv N hN, one_mulVec]
  have hEqual : v (fanCoords G hG z (i, false)) = v (fanCoords G hG z (i, true)) := by
    have h := remainingLabelGram_pair_difference G hG z i j k hij hik hjk v
    change (N *ᵥ v) (fanCoords G hG z (i, false)) - (N *ᵥ v) (fanCoords G hG z (i, true)) =
      12 * (v (fanCoords G hG z (i, false)) - v (fanCoords G hG z (i, true))) at h
    rw [hNv, hZero false, hZero true, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by decide))
  have hy : y = d - Bᵀ *ᵥ v := by
    change (1 - Bᵀ * (N⁻¹ * B)) *ᵥ d = _
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  change crossDifferences G hG z i j k y = _ ∧ P_Q *ᵥ oppositePart G hG z i j k hij hik hjk y = _
  constructor
  · funext a
    have hLabel (e : Bool) : fanCoords G hG z (i, e) ≠ selectedLabel G hG z (univ \ I) a := by
      intro h
      have he := congrArg (fanGroup G z hG) h
      rw [fanGroup_coords, fanGroup_selectedLabel] at he
      exact (commonLabel_ne i j k a).1 he.symm
    have hEval (e : Bool) : (Bᵀ *ᵥ v) (crossInRemaining G hG z i j k a e) =
        v (fanCoords G hG z (i, e)) + v (selectedLabel G hG z (univ \ I) a) :=
      fanIncidence_dot_labels G z (crossVertex G hG z i j k a e) _ _ (hLabel e)
        (labelsAt_crossVertex G hG z i j k a e) v
    have hRaw := crossAdjacencyDifferences_mulVec G hG z i j k x a
    change (crossAdjacencyDifferences G hG z i j k *ᵥ x) a =
      d (crossInRemaining G hG z i j k a false) - d (crossInRemaining G hG z i j k a true) at hRaw
    simp only [crossDifferences, hy, Pi.sub_apply, hEval, hEqual]
    linear_combination -hRaw
  · have hFit : oppositePart G hG z i j k hij hik hjk (Bᵀ *ᵥ v) =
        B_Qᵀ *ᵥ (v ∘ selectedLabel G hG z I) := by
      funext q
      obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG q.val)
      obtain ⟨p, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q a (by simp [hPair])
      obtain ⟨r, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q b (by simp [hPair])
      have hPR : p ≠ r := fun h => hab (congrArg (selectedLabel G hG z I) h)
      exact (fanIncidence_dot_labels G z q.val _ _ hab hPair v).trans
        (oppositeIncidence_transpose_apply G hG z I q p r hPR hPair
          (v ∘ selectedLabel G hG z I)).symm
    have hRestrict : oppositePart G hG z i j k hij hik hjk y =
        E_Q *ᵥ x - B_Qᵀ *ᵥ (v ∘ selectedLabel G hG z I) := by
      rw [hy, ← hFit]
      rfl
    have hB_Q : IsUnit (B_Q * B_Qᵀ).det :=
      oppositeLabelGram_isUnit G hG z I (card_group_triple i j k hij hik hjk)
    rw [hRestrict, mulVec_sub, mulVec_mulVec (v ∘ selectedLabel G hG z I) P_Q B_Qᵀ,
      show P_Q * B_Qᵀ = 0 from labelKernelProjection_mul_transpose B_Q hB_Q, zero_mulVec, sub_zero]

/-- The Gram of the corrected columns on the opposite rows after eliminating their six labels. -/
def oppositeResidualGram (I : Finset (Fin 7)) :
    Matrix (↥(disjointExterior G z hG I)) (↥(disjointExterior G z hG I)) K :=
  let E := correctedExteriorOn G z (oppositeRows G hG z I) (disjointExterior G z hG I)
  Eᵀ * (oppositeProjection G hG z I * E)

/-- The prediction of the opposite Gram from two windows and the eight
ordinary adjacency differences in the third. -/
def oppositeGramFromTwoWindows (i j k : Fin 7) :
    Matrix (↥(disjointExterior G z hG {i, j, k})) (↥(disjointExterior G z hG {i, j, k})) K :=
  let Δ := crossAdjacencyDifferences G hG z i j k
  twoWindowResidualGram G hG z i j k - Δᵀ * (crossDifferenceForm i j k * Δ)

set_option maxHeartbeats 1000000 in
/-- Each choice of the common group gives the same opposite Gram,
since the right hand side depends only on the set of three groups. -/
theorem oppositeGramFromTwoWindows_eq (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    oppositeGramFromTwoWindows G hG z i j k = oppositeResidualGram G hG z {i, j, k} := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let R := remainingExterior G hG z i j k
  let Q := oppositeRows G hG z I
  let B := remainingIncidence G hG z i j k
  let B_Q := selectedFanIncidence G hG z I Q
  let P := remainingProjection G hG z i j k
  let P_Q := oppositeProjection G hG z I
  let E := correctedExteriorOn G z R S
  let E_Q := correctedExteriorOn G z Q S
  let Δ := crossAdjacencyDifferences G hG z i j k
  have hN : IsUnit (B * Bᵀ).det := remainingLabelGram_det_isUnit G hG z i j k hij hik hjk
  have hN_Q : IsUnit (B_Q * B_Qᵀ).det :=
    oppositeLabelGram_isUnit G hG z I (card_group_triple i j k hij hik hjk)
  have hGram : twoWindowResidualGram G hG z i j k = (P * E)ᵀ * (P * E) := by
    rw [twoWindowResidualGram_eq G hG z]
    exact (labelKernelProjection_gram B hN E).symm
  have hGramQ : oppositeResidualGram G hG z I = (P_Q * E_Q)ᵀ * (P_Q * E_Q) :=
    (labelKernelProjection_gram B_Q hN_Q E_Q).symm
  change twoWindowResidualGram G hG z i j k - Δᵀ * (crossDifferenceForm i j k * Δ) =
    oppositeResidualGram G hG z I
  apply sub_eq_iff_eq_add.mpr
  rw [hGram, hGramQ]
  ext a b
  change (P * E).col a ⬝ᵥ (P * E).col b =
    (P_Q * E_Q).col a ⬝ᵥ (P_Q * E_Q).col b + Δ.col a ⬝ᵥ (crossDifferenceForm i j k *ᵥ Δ.col b)
  have hCol (s : ↥S) : (P * E).col s = P *ᵥ (E *ᵥ Pi.single s 1) := by
    rw [mulVec_mulVec, mulVec_single_one]
  have hBal (s : ↥S) : B *ᵥ (P * E).col s = 0 := by
    rw [hCol, mulVec_mulVec, show B * P = 0 from mul_labelKernelProjection B hN, zero_mulVec]
  have hPart (s : ↥S) : crossDifferences G hG z i j k ((P * E).col s) = Δ.col s ∧
      P_Q *ᵥ oppositePart G hG z i j k hij hik hjk ((P * E).col s) = (P_Q * E_Q).col s := by
    rw [hCol]
    let x : ↥S → K := Pi.single s 1
    have h := projected_response_parts G hG z i j k hij hik hjk x
    change crossDifferences G hG z i j k (P *ᵥ (E *ᵥ x)) = Δ *ᵥ x ∧
      P_Q *ᵥ oppositePart G hG z i j k hij hik hjk (P *ᵥ (E *ᵥ x)) = P_Q *ᵥ (E_Q *ᵥ x) at h
    rw [mulVec_mulVec x P_Q E_Q, show x = Pi.single s 1 from rfl, mulVec_single_one Δ,
      mulVec_single_one (P_Q * E_Q)] at h
    exact h
  have h := balanced_remaining_dot G hG z i j k hij hik hjk
    ((P * E).col a) ((P * E).col b) (hBal a) (hBal b)
  dsimp only at h
  rw [(hPart a).1, (hPart b).1, (hPart a).2, (hPart b).2] at h
  exact h

private theorem card_opposite_rows (I : Finset (Fin 7)) (hI : I.card = 3) :
    Fintype.card (↥(oppositeRows G hG z I)) = 12 := by
  rw [Fintype.card_coe, card_disjointExterior_eq, Finset.card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, hI]
  decide

theorem oppositeProjection_rank (I : Finset (Fin 7)) (hI : I.card = 3) :
    (oppositeProjection G hG z I).rank = 6 := by
  let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
  have h := labelKernelProjection_rank_add B (oppositeLabelGram_isUnit G hG z I hI)
  change (oppositeProjection G hG z I).rank + Fintype.card (I × Bool) =
    Fintype.card (↥(oppositeRows G hG z I)) at h
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hI, card_opposite_rows G hG z I hI] at h
  omega

theorem oppositeGramFromTwoWindows_rank_le (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (oppositeGramFromTwoWindows G hG z i j k).rank ≤ 6 := by
  rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk]
  unfold oppositeResidualGram
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans
    (oppositeProjection_rank G hG z {i, j, k} (card_group_triple i j k hij hik hjk)).le)

set_option maxHeartbeats 1000000 in
/-- The six label directions have square Gram determinant four.
Adjoining six projected graph columns forces a square principal minor. -/
theorem oppositeGramFromTwoWindows_det_principal_6 (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 6 → (↥(disjointExterior G z hG {i, j, k}))) :
    ∃ a : K, ((oppositeGramFromTwoWindows G hG z i j k).submatrix f f).det = a ^ 2 := by
  rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk]
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := oppositeRows G hG z I
  let B := selectedFanIncidence G hG z I Q
  let P := oppositeProjection G hG z I
  let E := correctedExteriorOn G z Q S
  let M := (P * E).submatrix id f
  let Y := fromRows B Mᵀ
  let U := (oppositeResidualGram G hG z I).submatrix f f
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hN : IsUnit (B * Bᵀ).det := oppositeLabelGram_isUnit G hG z I hI
  have hCard : Fintype.card (I × Bool ⊕ Fin 6) = Fintype.card (↥Q) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hI,
      Fintype.card_fin, card_opposite_rows G hG z I hI]
  have hOrth : B * M = 0 := by
    have h : B * (P * E) = 0 := by
      rw [← Matrix.mul_assoc, show B * P = 0 from mul_labelKernelProjection B hN, Matrix.zero_mul]
    ext a b
    exact congrFun (congrFun h a) (f b)
  have hGram : Mᵀ * M = U := by
    have h : (P * E)ᵀ * (P * E) = oppositeResidualGram G hG z I := labelKernelProjection_gram B hN E
    ext a b
    exact congrFun (congrFun h (f a)) (f b)
  have hOrth' : Mᵀ * Bᵀ = 0 := by
    have h := congrArg Matrix.transpose hOrth
    rwa [transpose_mul, transpose_zero] at h
  have hY : Y * Yᵀ = fromBlocks (B * Bᵀ) 0 0 U := by
    simp only [Y, transpose_fromRows, transpose_transpose, fromRows_mul_fromCols, hGram, hOrth, hOrth']
  obtain ⟨b, hb⟩ := det_gram_is_square Y hCard
  rw [hY, Matrix.det_fromBlocks_zero₂₁, show (B * Bᵀ).det = 4 from oppositeIncidence_gram_det G hG z I hI] at hb
  refine ⟨4 * b, ?_⟩
  change U.det = (4 * b) ^ 2
  calc
    U.det = (16 * 4) * U.det := by rw [show (16 * 4 : K) = 1 by decide, one_mul]
    _ = (4 * b) ^ 2 := by rw [mul_assoc, hb]; ring

private theorem opposite_response_on_three_kernel (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ x = 0) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := oppositeRows G hG z I
    let E := correctedExteriorOn G z Q S
    correctedExterior G z *ᵥ zeroExtend S x = zeroExtend Q (E *ᵥ x) := by
  intro I S Q E
  have hRows : correctedExteriorOn G z (disjointExterior G z hG {i, j}) S *ᵥ x = 0 ∧
      correctedExteriorOn G z (disjointExterior G z hG {i, k}) S *ᵥ x = 0 ∧
      correctedExteriorOn G z (disjointExterior G z hG {j, k}) S *ᵥ x = 0 := by
    simpa only [threeCorrectedWindows, fromRows_mulVec_zero_iff] using hx
  rw [mulVec_zeroExtend]
  funext w
  by_cases hw : w ∈ Q
  · exact (zeroExtend_apply_coe Q (E *ᵥ x) ⟨w, hw⟩).symm
  · rw [zeroExtend_apply_of_notMem _ _ hw]
    rcases mem_three_windows_or_opposite G hG z i j k hij hik hjk w with (h₁ | h₂ | h₃) | hQ
    · exact congrFun hRows.1 ⟨w, h₁⟩
    · exact congrFun hRows.2.1 ⟨w, h₂⟩
    · exact congrFun hRows.2.2 ⟨w, h₃⟩
    · exact False.elim (hw hQ)

set_option maxHeartbeats 800000 in
private theorem oppositeGram_on_three_kernel (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → K)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ x = 0) :
    let I : Finset (Fin 7) := {i, j, k}
    let S := disjointExterior G z hG I
    let Q := oppositeRows G hG z I
    let E := correctedExteriorOn G z Q S
    oppositeProjection G hG z I *ᵥ (E *ᵥ x) = -(oppositeAdjacency G hG z I *ᵥ x) ∧
      oppositeResidualGram G hG z I *ᵥ x = 0 := by
  intro I S Q E
  let B_Q := selectedFanIncidence G hG z I Q
  let P := oppositeProjection G hG z I
  let D := correctedExterior G z
  let H := exteriorSchur G z
  let x₀ := zeroExtend S x
  have hBalance : x₀ ∈ balancedExterior G z :=
    threeCorrectedWindows_kernel_balanced G hG z i j k hij hik hjk x hx
  have hD : D *ᵥ x₀ = H *ᵥ x₀ := correctedExterior_mulVec_of_balanced G z hG x₀ hBalance
  have hSupp : D *ᵥ x₀ = zeroExtend Q (E *ᵥ x) :=
    opposite_response_on_three_kernel G hG z i j k hij hik hjk x hx
  have hBal : fanIncidence G z *ᵥ (D *ᵥ x₀) = 0 := by
    rw [hD, mulVec_mulVec, fanIncidence_mul_exteriorSchur G z hG, zero_mulVec]
  have hInc : B_Q *ᵥ (E *ᵥ x) = 0 := by
    rw [hSupp, mulVec_zeroExtend] at hBal
    funext a
    exact congrFun hBal (selectedLabel G hG z I a)
  have hFixed : P *ᵥ (E *ᵥ x) = E *ᵥ x := labelKernelProjection_fixes B_Q _ hInc
  have hDy : D *ᵥ (D *ᵥ x₀) = 0 := by
    apply (correctedExterior_mulVec_eq_zero_iff G z hG _).mpr
    refine ⟨LinearMap.mem_ker.mpr hBal, ?_⟩
    rw [hD, mulVec_mulVec, exteriorSchur_mul_self G z hG, zero_mulVec]
  have hET : Eᵀ = correctedExteriorOn G z S Q := by
    simp only [E, correctedExteriorOn, transpose_submatrix, correctedExterior_transpose]
  refine ⟨hFixed.trans (correctedOpposite_mulVec_of_balanced G hG z I x hBalance), ?_⟩
  change (Eᵀ * (P * E)) *ᵥ x = 0
  rw [← mulVec_mulVec, ← mulVec_mulVec, hFixed, hET]
  rw [hSupp, mulVec_zeroExtend] at hDy
  funext w
  exact congrFun hDy w.val

set_option maxHeartbeats 1000000 in
/-- The known opposite Gram and the additional opposite equations
share the six dimensions orthogonal to the selected labels. -/
theorem oppositeGramFromTwoWindows_rank_add_opposite_le (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let C := threeCorrectedWindows G hG z i j k
    let q := finrank K ((oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker).range
    (oppositeGramFromTwoWindows G hG z i j k).rank + 2 * q ≤ 6 := by
  dsimp only
  rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk]
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := oppositeRows G hG z I
  let A := oppositeAdjacency G hG z I
  let P := oppositeProjection G hG z I
  let E := correctedExteriorOn G z Q S
  let U := oppositeResidualGram G hG z I
  let C := threeCorrectedWindows G hG z i j k
  have hSymm : Pᵀ = P := labelKernelProjection_transpose (selectedFanIncidence G hG z I Q)
  have h := symmetric_compression_rank_with_kernel_failures P hSymm E
  change U.rank + 2 * finrank K ((P * E).mulVecLin.domRestrict U.mulVecLin.ker).range ≤ P.rank at h
  have hRange : (A.mulVecLin.domRestrict C.mulVecLin.ker).range ≤
      ((P * E).mulVecLin.domRestrict U.mulVecLin.ker).range := by
    rintro y ⟨x, rfl⟩
    obtain ⟨hProj, hZero⟩ :=
      oppositeGram_on_three_kernel G hG z i j k hij hik hjk x.val (LinearMap.mem_ker.mp x.property)
    have hMem : x.val ∈ U.mulVecLin.ker := LinearMap.mem_ker.mpr hZero
    refine ⟨-⟨x.val, hMem⟩, ?_⟩
    change (P * E) *ᵥ (-x.val) = A *ᵥ x.val
    rw [mulVec_neg, ← mulVec_mulVec, hProj, neg_neg]
  have hFinrank : finrank K (A.mulVecLin.domRestrict C.mulVecLin.ker).range ≤
      finrank K ((P * E).mulVecLin.domRestrict U.mulVecLin.ker).range := Submodule.finrank_mono hRange
  have hRank : P.rank = 6 := oppositeProjection_rank G hG z I (card_group_triple i j k hij hik hjk)
  change U.rank + 2 * finrank K (A.mulVecLin.domRestrict C.mulVecLin.ker).range ≤ 6
  omega

end

end FloodAsymmetryOppositeGram

end

section

/-!
# Adjacency constraints on the opposite block

The selected label sums and the opposite Gram are known from two
windows and the paired differences of the third. The label sums
force entries of the missing binary block, and a full principal Gram
minor gives a linear system for its possible completions.
-/

namespace FloodAsymmetryOppositeCompletion

open Matrix Finset Module FloodGraphFoundation
open FloodAsymmetrySharedTriangles FloodAsymmetryExteriorOperator FloodAsymmetryRootFrame
open FloodAsymmetryRootCount FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryBalancedWindows FloodAsymmetryRemainingGram
open FloodAsymmetryOppositeGram
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

theorem correctedOpposite_entry (I : Finset (Fin 7))
    (q : ↥(oppositeRows G hG z I)) (w : ↥(disjointExterior G z hG I)) :
    correctedExteriorOn G z (oppositeRows G hG z I) (disjointExterior G z hG I) q w =
      -1 - oppositeAdjacency G hG z I q w := by
  have hGrp : labelGroups G z hG q.val ⊆ I := groups_subset_of_mem_opposite G hG z I q.property
  have hNe : q.val ≠ w.val := by
    intro hEq
    have hC := card_labelGroups G z hG q.val
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hC]; decide)
    exact Finset.disjoint_left.mp (mem_filter.mp w.property).2
      (show a ∈ labelGroups G z hG w.val from hEq ▸ ha) (hGrp ha)
  change correctedExterior G z q.val w.val = _
  rw [correctedExterior_entry, if_neg hNe]
  change 3 * 0 - G.adjMatrix K q.val.val w.val.val - 1 = -1 - G.adjMatrix K q.val.val w.val.val
  ring

private theorem selectedLabel_not_adj_common (I : Finset (Fin 7))
    (a : I × Bool) (w : ↥(disjointExterior G z hG I)) :
    ¬G.Adj (selectedLabel G hG z I a).val w.val.val := by
  intro ha
  have hL := (mem_labelsAt G z w.val.val (selectedLabel G hG z I a)).mpr ha.symm
  have hGroup : a.1.val ∈ labelGroups G z hG w.val := by
    rw [← fanGroup_selectedLabel G hG z I a]
    exact mem_image_of_mem _ hL
  exact disjoint_left.mp (mem_filter.mp w.property).2 hGroup a.1.property

/-- The opposite rows incident to a selected label that are adjacent to the
given common column. -/
def oppositeNeighborsAtLabel (I : Finset (Fin 7)) (a : I × Bool)
    (w : ↥(disjointExterior G z hG I)) : Finset (↥(oppositeRows G hG z I)) :=
  univ.filter fun q => selectedLabel G hG z I a ∈ labelsAt G z q.val.val ∧ G.Adj q.val.val w.val.val

theorem oppositeNeighborsAtLabel_card_le_two (I : Finset (Fin 7)) (a : I × Bool)
    (w : ↥(disjointExterior G z hG I)) :
    (oppositeNeighborsAtLabel G hG z I a w).card ≤ 2 := by
  let u := selectedLabel G hG z I a
  let f := fun q : ↥(oppositeRows G hG z I) => q.val.val
  have hNe : u.val ≠ w.val.val := fun he =>
    ((mem_exterior G).mp w.val.property).2 (he ▸ fan_adj G u)
  have hTo : Set.MapsTo f (oppositeNeighborsAtLabel G hG z I a w) (commons G u.val w.val.val) := by
    intro q hq
    have h := (mem_filter.mp hq).2
    exact (mem_commons G).mpr ⟨((mem_labelsAt G z q.val.val u).mp h.1).symm, h.2.symm⟩
  have h := Finset.card_le_card_of_injOn f hTo
    (fun _ _ _ _ he => Subtype.ext (Subtype.ext he))
  rwa [commons_card, hG.of_not_adj hNe (selectedLabel_not_adj_common G hG z I a w)] at h

/-- The visible label sum is minus four minus the number of adjacent
opposite vertices that carry that label. -/
theorem oppositeLabelSums_margin (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : (↥({i, j, k} : Finset (Fin 7))) × Bool)
    (w : ↥(disjointExterior G z hG {i, j, k})) :
    oppositeLabelSumsFromTwoWindows G hG z i j k a w =
      -4 - ((oppositeNeighborsAtLabel G hG z {i, j, k} a w).card : K) := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := oppositeRows G hG z I
  change I × Bool at a
  change ↥S at w
  let B := selectedFanIncidence G hG z I Q
  let C := oppositeAdjacency G hG z I
  let E := correctedExteriorOn G z Q S
  have hLabels : (∑ q : Q, B a q) = 4 :=
    oppositeIncidence_row_sum_four G hG z I (card_group_triple i j k hij hik hjk) a
  have hCount : (∑ q : Q, B a q * C q w) = ((oppositeNeighborsAtLabel G hG z I a w).card : K) := by
    have hTerm (q : Q) : B a q * C q w =
        if selectedLabel G hG z I a ∈ labelsAt G z q.val.val ∧ G.Adj q.val.val w.val.val then 1 else 0 := by
      simp only [B, selectedFanIncidence, Matrix.submatrix_apply, fanIncidence_entry, C,
        oppositeAdjacency, SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp_all
    simp only [hTerm, Finset.sum_boole]
    rfl
  rw [oppositeLabelSumsFromTwoWindows_eq G hG z i j k hij hik hjk]
  change (B * E) a w = -4 - ((oppositeNeighborsAtLabel G hG z I a w).card : K)
  have hEntry (q : Q) : E q w = -1 - C q w := correctedOpposite_entry G hG z I q w
  simp only [Matrix.mul_apply, hEntry, mul_sub, mul_neg, mul_one, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [hCount, hLabels]

/-- A visible label sum of minus four forces every corresponding
opposite adjacency to vanish. -/
theorem oppositeLabelSum_forces_entry (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : (↥({i, j, k} : Finset (Fin 7))) × Bool)
    (q : ↥(oppositeRows G hG z {i, j, k})) (w : ↥(disjointExterior G z hG {i, j, k}))
    (hLabel : selectedLabel G hG z {i, j, k} a ∈ labelsAt G z q.val.val)
    (hSum : oppositeLabelSumsFromTwoWindows G hG z i j k a w = -4) :
    correctedExteriorOn G z (oppositeRows G hG z {i, j, k}) (disjointExterior G z hG {i, j, k}) q w = -1 := by
  let I : Finset (Fin 7) := {i, j, k}
  let F := oppositeNeighborsAtLabel G hG z I a w
  have hCard := oppositeNeighborsAtLabel_card_le_two G hG z I a w
  have h := oppositeLabelSums_margin G hG z i j k hij hik hjk a w
  rw [hSum] at h
  have hCast : (F.card : K) = 0 := by
    change -4 = -4 - (F.card : K) at h
    linear_combination h
  have hEmpty : F.card = 0 := by
    have hLe : F.card ≤ 2 := hCard
    have hVal := congrArg ZMod.val hCast
    rwa [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (show F.card < 7 by omega)] at hVal
  have hAdj : ¬ G.Adj q.val.val w.val.val := by
    intro hadj
    have hm : q ∈ F := mem_filter.mpr ⟨mem_univ _, hLabel, hadj⟩
    have hPos := Finset.card_pos.mpr ⟨q, hm⟩
    omega
  rw [correctedOpposite_entry]
  simp [oppositeAdjacency, SimpleGraph.adjMatrix_apply, hAdj]

section Basis

variable {R D : Type*} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]

private theorem projection_from_column_gram (P : Matrix R R K) (L : Matrix R D K)
    (hSymm : Pᵀ = P) (hPL : P * L = L) (hRank : P.rank ≤ Fintype.card D)
    (hM : IsUnit (Lᵀ * L).det) :
    L * ((Lᵀ * L)⁻¹ * Lᵀ) = P := by
  let M := Lᵀ * L
  let T := L * (M⁻¹ * Lᵀ)
  have hRankM : M.rank = Fintype.card D := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hM)
  have hRankL : Fintype.card D ≤ L.rank := hRankM.symm.le.trans (rank_mul_le_right Lᵀ L)
  have hLe : L.mulVecLin.range ≤ P.mulVecLin.range := by
    rw [← hPL, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hRange : L.mulVecLin.range = P.mulVecLin.range :=
    Submodule.eq_of_le_of_finrank_le hLe (hRank.trans hRankL)
  have hTM : T * L = L := by
    change (L * (M⁻¹ * Lᵀ)) * L = L
    rw [Matrix.mul_assoc L, Matrix.mul_assoc M⁻¹,
      show Lᵀ * L = M from rfl, nonsing_inv_mul M hM, Matrix.mul_one]
  have hTP : T * P = P := by
    ext q j
    have hCol : P.col j ∈ P.mulVecLin.range := ⟨Pi.single j 1, mulVec_single_one P j⟩
    rw [← hRange] at hCol
    obtain ⟨x, hx⟩ := hCol
    change L *ᵥ x = P.col j at hx
    have hAct : T *ᵥ P.col j = P.col j := by
      rw [← hx, mulVec_mulVec, hTM]
    exact congrFun hAct q
  have hPT : P * T = T := by
    change P * (L * (M⁻¹ * Lᵀ)) = L * (M⁻¹ * Lᵀ)
    rw [← Matrix.mul_assoc, hPL]
  have hSymmM : Mᵀ = M := by simp [M, transpose_mul]
  have hSymmT : Tᵀ = T := by
    simp only [T, transpose_mul, transpose_transpose, transpose_nonsing_inv, hSymmM, Matrix.mul_assoc]
  have h := congrArg Matrix.transpose hPT
  rw [transpose_mul, hSymmT, hSymm, hTP] at h
  exact h.symm

end Basis

/-- The part of the opposite block fixed by the six visible label sums. -/
def oppositeLabelPart (i j k : Fin 7) :
    Matrix (↥(oppositeRows G hG z {i, j, k})) (↥(disjointExterior G z hG {i, j, k})) K :=
  let I : Finset (Fin 7) := {i, j, k}
  let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
  Bᵀ * ((B * Bᵀ)⁻¹ * oppositeLabelSumsFromTwoWindows G hG z i j k)

set_option maxHeartbeats 2000000 in
/-- A nonsingular principal minor of order six supplies coordinates for
all projected opposite columns. The rest of the block is the known label part. -/
theorem oppositeBlock_from_principal_minor (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 6 → (↥(disjointExterior G z hG {i, j, k})))
    (hInvertible : IsUnit ((oppositeGramFromTwoWindows G hG z i j k).submatrix f f).det) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let B := selectedFanIncidence G hG z I Q
    let E := correctedExteriorOn G z Q S
    let P := oppositeProjection G hG z I
    let U := oppositeGramFromTwoWindows G hG z i j k
    let M := U.submatrix f f
    let L := (P * E).submatrix id f
    B * L = 0 ∧ Lᵀ * L = M ∧ L * (M⁻¹ * Lᵀ) = P ∧
      E = oppositeLabelPart G hG z i j k + L * (M⁻¹ * U.submatrix f id) := by
  intro I Q S B E P U M L
  let T := oppositeLabelSumsFromTwoWindows G hG z i j k
  change IsUnit M.det at hInvertible
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hN : IsUnit (B * Bᵀ).det := oppositeLabelGram_isUnit G hG z I hI
  have hSymm : Pᵀ = P := labelKernelProjection_transpose B
  have hRank : P.rank = 6 := oppositeProjection_rank G hG z I hI
  have hL : P * L = L := by
    have h := labelKernelProjection_mul_self B hN
    change P * P = P at h
    have hp : P * (P * E) = P * E := by rw [← Matrix.mul_assoc, h]
    ext q a
    exact congrFun (congrFun hp q) (f a)
  have hBal : B * L = 0 := by
    have h := mul_labelKernelProjection B hN
    change B * P = 0 at h
    have hb : B * (P * E) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
    ext q a
    exact congrFun (congrFun hb q) (f a)
  have hGram : (P * E)ᵀ * (P * E) = U := by
    change _ = oppositeGramFromTwoWindows G hG z i j k
    rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk]
    exact labelKernelProjection_gram B hN E
  have hM : Lᵀ * L = M := by
    ext a b
    exact congrFun (congrFun hGram (f a)) (f b)
  have hIso : IsUnit (Lᵀ * L).det := by rw [hM]; exact hInvertible
  have hP : L * (M⁻¹ * Lᵀ) = P := by
    have h := projection_from_column_gram P L hSymm hL (by rw [hRank, Fintype.card_fin]) hIso
    rwa [hM] at h
  have hCross : Lᵀ * (P * E) = U.submatrix f id := by
    ext a w
    exact congrFun (congrFun hGram (f a)) w
  have hProj : P * E = L * (M⁻¹ * U.submatrix f id) := by
    rw [← hCross, ← Matrix.mul_assoc M⁻¹, ← Matrix.mul_assoc L, hP,
      ← Matrix.mul_assoc P, show P * P = P from labelKernelProjection_mul_self B hN]
  have hT : T = B * E := oppositeLabelSumsFromTwoWindows_eq G hG z i j k hij hik hjk
  refine ⟨hBal, hM, hP, ?_⟩
  change E = Bᵀ * ((B * Bᵀ)⁻¹ * T) + L * (M⁻¹ * U.submatrix f id)
  rw [← hProj, hT]
  change E = Bᵀ * ((B * Bᵀ)⁻¹ * (B * E)) + (1 - Bᵀ * ((B * Bᵀ)⁻¹ * B)) * E
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [add_comm, sub_add_cancel]

/-- These equations are linear in the lifted rows and their
symmetric quadratic variables. The remaining arguments come from the
visible windows, their labels, and the selected Gram minor. -/
structure OppositeLinearConstraints {F Q S : Type*} [Fintype Q]
    (B : Matrix F Q K) (T : Matrix F S K) (P : Matrix Q Q K)
    (M : Matrix (Fin 6) (Fin 6) K) (A : Matrix (Fin 6) S K) (C : Matrix Q S K)
    (L : Matrix Q (Fin 6) K) (X : Q → Matrix (Fin 6) (Fin 6) K) : Prop where
  labelBalance : B * L = 0
  momentSum : (∑ q, X q) = M
  momentSymmetry : ∀ q, (X q)ᵀ = X q
  rowNorm : ∀ q, (M⁻¹ * X q).trace = P q q
  binaryEquation : ∀ q w, (Aᵀ * X q * A) w w +
    (2 * C q w + 3) * (L * A) q w + (C q w + 1) * (C q w + 2) = 0
  forcedEntry : ∀ a q w, B a q = 1 → T a w = -4 → C q w + (L * A) q w = -1

set_option maxHeartbeats 2000000 in
/-- Every actual completion solves the linear system determined by the
two windows and the eight differences. Incompatibility of that system
therefore excludes the visible data. -/
theorem oppositeLinearSystem_feasible (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 6 → (↥(disjointExterior G z hG {i, j, k})))
    (hInvertible : IsUnit ((oppositeGramFromTwoWindows G hG z i j k).submatrix f f).det) :
    let I : Finset (Fin 7) := {i, j, k}
    let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
    let T := oppositeLabelSumsFromTwoWindows G hG z i j k
    let P := oppositeProjection G hG z I
    let U := oppositeGramFromTwoWindows G hG z i j k
    let M := U.submatrix f f
    let A := M⁻¹ * U.submatrix f id
    let C := oppositeLabelPart G hG z i j k
    ∃ L X, OppositeLinearConstraints B T P M A C L X := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let S := disjointExterior G z hG I
  let B := selectedFanIncidence G hG z I Q
  let T := oppositeLabelSumsFromTwoWindows G hG z i j k
  let P := oppositeProjection G hG z I
  let E := correctedExteriorOn G z Q S
  let U := oppositeGramFromTwoWindows G hG z i j k
  let M := U.submatrix f f
  let A := M⁻¹ * U.submatrix f id
  let C := oppositeLabelPart G hG z i j k
  let L := (P * E).submatrix id f
  let X (q : Q) := vecMulVec (L.row q) (L.row q)
  have h := oppositeBlock_from_principal_minor G hG z i j k hij hik hjk f hInvertible
  change B * L = 0 ∧ Lᵀ * L = M ∧ L * (M⁻¹ * Lᵀ) = P ∧ E = C + L * A at h
  obtain ⟨hBal, hM, hP, hE⟩ := h
  change ∃ Y X, OppositeLinearConstraints B T P M A C Y X
  refine ⟨L, X, ⟨hBal, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hM]
    ext a b
    simp only [Matrix.sum_apply, X, vecMulVec_apply, row_apply, Matrix.mul_apply, transpose_apply]
    rfl
  · intro q
    change (vecMulVec (L.row q) (L.row q))ᵀ = _
    rw [transpose_vecMulVec]
  · intro q
    change (M⁻¹ * vecMulVec (L.row q) (L.row q)).trace = P q q
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact congrFun (congrFun hP q) q
  · intro q w
    have hX : (Aᵀ * X q * A) w w = ((L * A) q w) ^ 2 := by
      dsimp only [X]
      rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose, vecMulVec_apply, pow_two]
      rfl
    have hBinary : (E q w + 1) * (E q w + 2) = 0 := by
      have hEntry : E q w = -1 - oppositeAdjacency G hG z I q w := correctedOpposite_entry G hG z I q w
      rw [hEntry]
      simp only [oppositeAdjacency, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      split_ifs <;> decide
    rw [hE, Matrix.add_apply] at hBinary
    rw [hX]
    linear_combination hBinary
  · intro a q w ha ht
    have hMem : selectedLabel G hG z I a ∈ labelsAt G z q.val.val := by
      by_contra hn
      change fanIncidence G z (selectedLabel G hG z I a) q.val = 1 at ha
      rw [fanIncidence_entry, if_neg hn] at ha
      exact (by decide : (0 : K) ≠ 1) ha
    have hForced : E q w = -1 :=
      oppositeLabelSum_forces_entry G hG z i j k hij hik hjk a q w hMem ht
    rwa [hE, Matrix.add_apply] at hForced

/-- Rows for which neither of the two label sums forces an absent edge. -/
def eligibleOppositeRows (i j k : Fin 7) (w : ↥(disjointExterior G z hG {i, j, k})) :
    Finset (↥(oppositeRows G hG z {i, j, k})) := by
  classical
  exact univ.filter fun q => ∀ a, selectedLabel G hG z {i, j, k} a ∈ labelsAt G z q.val.val →
    oppositeLabelSumsFromTwoWindows G hG z i j k a w ≠ -4

set_option maxHeartbeats 1500000 in
/-- If at most one opposite row can carry an adjacency, equal label
sums force equal opposite columns and hence equal visible Gram columns.
This condition applies also when the opposite Gram has rank below six. -/
theorem oppositeGram_columns_eq_of_one_eligible_row (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v w : ↥(disjointExterior G z hG {i, j, k}))
    (hSame : ∀ a, oppositeLabelSumsFromTwoWindows G hG z i j k a v =
      oppositeLabelSumsFromTwoWindows G hG z i j k a w)
    (hFew : (eligibleOppositeRows G hG z i j k v).card ≤ 1) :
    (oppositeGramFromTwoWindows G hG z i j k).col v = (oppositeGramFromTwoWindows G hG z i j k).col w := by
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let S := disjointExterior G z hG I
  let B := selectedFanIncidence G hG z I Q
  let P := oppositeProjection G hG z I
  let E := correctedExteriorOn G z Q S
  let T := oppositeLabelSumsFromTwoWindows G hG z i j k
  let F := eligibleOppositeRows G hG z i j k v
  have hT : T = B * E := oppositeLabelSumsFromTwoWindows_eq G hG z i j k hij hik hjk
  have hOutside (q : Q) (hq : q ∉ F) : E q v = E q w := by
    have hWitness : ∃ a, selectedLabel G hG z I a ∈ labelsAt G z q.val.val ∧ T a v = -4 := by
      by_contra hn
      apply hq
      change q ∈ eligibleOppositeRows G hG z i j k v
      unfold eligibleOppositeRows
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro a ha he
      exact hn ⟨a, ha, he⟩
    obtain ⟨a, ha, hm⟩ := hWitness
    have hV : E q v = -1 := oppositeLabelSum_forces_entry G hG z i j k hij hik hjk a q v ha hm
    have hW : E q w = -1 := oppositeLabelSum_forces_entry G hG z i j k hij hik hjk a q w ha
      ((hSame a).symm.trans hm)
    exact hV.trans hW.symm
  have hCols : E.col v = E.col w := by
    funext q
    change E q v = E q w
    by_cases hq : q ∈ F
    · have hPos : 0 < (labelsAt G z q.val.val).card := by rw [card_labelsAt G z hG q.val]; decide
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hPos
      obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q b hb
      have hEntry : B a q = 1 := by
        change fanIncidence G z (selectedLabel G hG z I a) q.val = 1
        rw [fanIncidence_entry, if_pos hb]
      have hSum : (∑ r : Q, B a r * (E r v - E r w)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        change (B * E) a v - (B * E) a w = 0
        rw [← hT, show T a v = T a w from hSame a, sub_self]
      have hSmall : F.card ≤ 1 := hFew
      rw [Finset.sum_eq_single q] at hSum
      · rw [hEntry, one_mul, sub_eq_zero] at hSum
        exact hSum
      · intro r _ hr
        have hNot : r ∉ F := fun hm => hr (Finset.card_le_one.mp hSmall r hm q hq)
        rw [hOutside r hNot, sub_self, mul_zero]
      · simp
    · exact hOutside q hq
  rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk]
  change Eᵀ *ᵥ (P *ᵥ E.col v) = Eᵀ *ᵥ (P *ᵥ E.col w)
  rw [hCols]

/-- The opposite neighbours of a common column, counted on the twelve opposite rows. -/
def oppositeColumnNeighbors (I : Finset (Fin 7)) (w : ↥(disjointExterior G z hG I)) :
    Finset (↥(oppositeRows G hG z I)) :=
  univ.filter fun q => G.Adj q.val.val w.val.val

/-- Label incidence on the twelve opposite vertices in a chosen coefficient ring. -/
def oppositeIncidenceOver (F : Type*) [Semiring F] (I : Finset (Fin 7)) :
    Matrix (I × Bool) (↥(oppositeRows G hG z I)) F :=
  of fun a q => if selectedLabel G hG z I a ∈ labelsAt G z q.val.val then 1 else 0

theorem oppositeIncidenceOver_column_sum (F : Type*) [Semiring F]
    (I : Finset (Fin 7)) (q : ↥(oppositeRows G hG z I)) :
    (∑ a : I × Bool, oppositeIncidenceOver G hG z F I a q) = 2 := by
  obtain ⟨u, v, huv, hLabels⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG q.val)
  obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q u (by simp [hLabels])
  obtain ⟨b, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q v (by simp [hLabels])
  have hNe : a ≠ b := fun h => huv (congrArg (selectedLabel G hG z I) h)
  have hSet : (univ.filter fun p : I × Bool => selectedLabel G hG z I p ∈ labelsAt G z q.val.val) =
      {a, b} := by
    ext p
    simp [hLabels, (selectedLabel_injective G hG z I).eq_iff]
  change (∑ a : I × Bool, if selectedLabel G hG z I a ∈ labelsAt G z q.val.val then (1 : F) else 0) = 2
  rw [← Finset.sum_filter, hSet, Finset.sum_pair hNe, one_add_one_eq_two]

theorem opposite_label_counts_sum (I : Finset (Fin 7)) (w : ↥(disjointExterior G z hG I)) :
    (∑ a : I × Bool, (oppositeNeighborsAtLabel G hG z I a w).card) =
      2 * (oppositeColumnNeighbors G hG z I w).card := by
  let Q := oppositeRows G hG z I
  let hit (a : I × Bool) (q : Q) :=
    selectedLabel G hG z I a ∈ labelsAt G z q.val.val ∧ G.Adj q.val.val w.val.val
  have hLabel (a : I × Bool) :
      (∑ q : Q, if hit a q then (1 : ℕ) else 0) = (oppositeNeighborsAtLabel G hG z I a w).card := by
    rw [← Finset.sum_filter]
    simp [hit, oppositeNeighborsAtLabel, Q]
  have hRow (q : Q) :
      (∑ a : I × Bool, if hit a q then (1 : ℕ) else 0) = if G.Adj q.val.val w.val.val then 2 else 0 := by
    by_cases h : G.Adj q.val.val w.val.val
    · simp only [hit, h, and_true, if_true]
      exact oppositeIncidenceOver_column_sum G hG z ℕ I q
    · simp [hit, h]
  calc
    _ = ∑ a, ∑ q : Q, if hit a q then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun a _ => (hLabel a).symm)
    _ = ∑ q : Q, ∑ a, if hit a q then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ q : Q, if G.Adj q.val.val w.val.val then (2 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun q _ => hRow q)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [oppositeColumnNeighbors, Q, mul_comm]

theorem oppositeColumnNeighbors_card_le_six (I : Finset (Fin 7)) (hI : I.card = 3)
    (w : ↥(disjointExterior G z hG I)) :
    (oppositeColumnNeighbors G hG z I w).card ≤ 6 := by
  have h := Finset.sum_le_sum
    (s := (univ : Finset (I × Bool))) (fun a _ => oppositeNeighborsAtLabel_card_le_two G hG z I a w)
  rw [opposite_label_counts_sum G hG z I w] at h
  simp only [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    hI, nsmul_eq_mul] at h
  omega

/-- The integral opposite degree, read from the residues of the six label margins. -/
def oppositeDegreeFromTwoWindows (i j k : Fin 7) (w : ↥(disjointExterior G z hG {i, j, k})) : ℕ :=
  (∑ a : (↥({i, j, k} : Finset (Fin 7))) × Bool,
    (-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val) / 2

theorem oppositeMarginFromTwoWindows_eq (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : (↥({i, j, k} : Finset (Fin 7))) × Bool)
    (w : ↥(disjointExterior G z hG {i, j, k})) :
    (-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val =
      (oppositeNeighborsAtLabel G hG z {i, j, k} a w).card := by
  let I : Finset (Fin 7) := {i, j, k}
  have h : -4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w =
      ((oppositeNeighborsAtLabel G hG z I a w).card : K) := by
    rw [oppositeLabelSums_margin G hG z i j k hij hik hjk a w]
    ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hc := oppositeNeighborsAtLabel_card_le_two G hG z I a w
  omega

theorem oppositeDegreeFromTwoWindows_eq (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (w : ↥(disjointExterior G z hG {i, j, k})) :
    oppositeDegreeFromTwoWindows G hG z i j k w = (oppositeColumnNeighbors G hG z {i, j, k} w).card := by
  let I : Finset (Fin 7) := {i, j, k}
  change (∑ a : I × Bool, (-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val) / 2 =
    (oppositeColumnNeighbors G hG z I w).card
  rw [show (∑ a : I × Bool, (-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val) =
    ∑ a : I × Bool, (oppositeNeighborsAtLabel G hG z I a w).card from
      Finset.sum_congr rfl (fun a _ => oppositeMarginFromTwoWindows_eq G hG z i j k hij hik hjk a w),
    opposite_label_counts_sum G hG z I w]
  omega

private theorem sum_opposite_adjacency {F : Type*} [Semiring F] (I : Finset (Fin 7))
    (w : ↥(disjointExterior G z hG I)) :
    (∑ q : ↥(oppositeRows G hG z I), G.adjMatrix F q.val.val w.val.val) =
      ((oppositeColumnNeighbors G hG z I w).card : F) := by
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, oppositeColumnNeighbors]

private theorem sum_opposite_adjacency_product {F : Type*} [Semiring F] (I : Finset (Fin 7))
    (v w : ↥(disjointExterior G z hG I)) :
    (∑ q : ↥(oppositeRows G hG z I),
      G.adjMatrix F q.val.val v.val.val * G.adjMatrix F q.val.val w.val.val) =
      (((oppositeColumnNeighbors G hG z I v) ∩ (oppositeColumnNeighbors G hG z I w)).card : F) := by
  have hTerm (q : ↥(oppositeRows G hG z I)) :
      G.adjMatrix F q.val.val v.val.val * G.adjMatrix F q.val.val w.val.val =
        if G.Adj q.val.val v.val.val ∧ G.Adj q.val.val w.val.val then 1 else 0 := by
    by_cases hv : G.Adj q.val.val v.val.val <;> by_cases hw : G.Adj q.val.val w.val.val <;>
      simp [SimpleGraph.adjMatrix_apply, hv, hw]
  have hSet : (univ.filter fun q : ↥(oppositeRows G hG z I) =>
      G.Adj q.val.val v.val.val ∧ G.Adj q.val.val w.val.val) =
      (oppositeColumnNeighbors G hG z I v) ∩ (oppositeColumnNeighbors G hG z I w) := by
    ext q
    simp only [oppositeColumnNeighbors, mem_filter, mem_inter, mem_univ, true_and]
  simp only [hTerm, Finset.sum_boole, hSet]

/-- The ordinary integral adjacency Gram of the opposite block, decoded
from the projected Gram and the label sums in the visible data. -/
def oppositeIntegralGramFromTwoWindows (i j k : Fin 7) :
    Matrix (↥(disjointExterior G z hG {i, j, k})) (↥(disjointExterior G z hG {i, j, k})) ℕ :=
  let I : Finset (Fin 7) := {i, j, k}
  let B := selectedFanIncidence G hG z I (oppositeRows G hG z I)
  let T := oppositeLabelSumsFromTwoWindows G hG z i j k
  let D := oppositeGramFromTwoWindows G hG z i j k + Tᵀ * ((B * Bᵀ)⁻¹ * T)
  of fun v w => (D v w - 12 - (oppositeDegreeFromTwoWindows G hG z i j k v : K) -
    (oppositeDegreeFromTwoWindows G hG z i j k w : K)).val

set_option maxHeartbeats 2000000 in
/-- The residue suffices because every opposite column has at most six
adjacencies. The decoded Gram is exact at every projected rank. -/
theorem oppositeIntegralGramFromTwoWindows_eq (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v w : ↥(disjointExterior G z hG {i, j, k})) :
    oppositeIntegralGramFromTwoWindows G hG z i j k v w =
      ((oppositeColumnNeighbors G hG z {i, j, k} v) ∩
        (oppositeColumnNeighbors G hG z {i, j, k} w)).card := by
  let I : Finset (Fin 7) := {i, j, k}
  let S := disjointExterior G z hG I
  let Q := oppositeRows G hG z I
  change ↥S at v
  change ↥S at w
  let B := selectedFanIncidence G hG z I Q
  let N := B * Bᵀ
  let A := oppositeAdjacency G hG z I
  let E := correctedExteriorOn G z Q S
  let U := oppositeGramFromTwoWindows G hG z i j k
  let T := oppositeLabelSumsFromTwoWindows G hG z i j k
  let d (x : S) := (oppositeColumnNeighbors G hG z I x).card
  let c := ((oppositeColumnNeighbors G hG z I v) ∩ (oppositeColumnNeighbors G hG z I w)).card
  have hI : I.card = 3 := card_group_triple i j k hij hik hjk
  have hQ : Fintype.card (↥Q) = 12 := by
    rw [Fintype.card_coe]
    exact card_three_triangle_opposite G hG z i j k hij hik hjk
  have hT : T = B * E := oppositeLabelSumsFromTwoWindows_eq G hG z i j k hij hik hjk
  have hGram : U + Tᵀ * (N⁻¹ * T) = Eᵀ * E := by
    change oppositeGramFromTwoWindows G hG z i j k + Tᵀ * (N⁻¹ * T) = _
    rw [oppositeGramFromTwoWindows_eq G hG z i j k hij hik hjk, hT]
    change Eᵀ * ((1 - Bᵀ * (N⁻¹ * B)) * E) + (B * E)ᵀ * (N⁻¹ * (B * E)) = Eᵀ * E
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc, transpose_mul,
      sub_add_cancel]
  have hWeight (x : S) : (∑ q : Q, A q x) = (d x : K) := sum_opposite_adjacency G hG z I x
  have hCommon : (∑ q : Q, A q v * A q w) = (c : K) := sum_opposite_adjacency_product G hG z I v w
  have hValue : (Eᵀ * E) v w = 12 + (d v : K) + (d w : K) + (c : K) := by
    have hTerm (q : Q) : E q v * E q w = 1 + A q v + A q w + A q v * A q w := by
      have hV : E q v = -1 - A q v := correctedOpposite_entry G hG z I q v
      have hW : E q w = -1 - A q w := correctedOpposite_entry G hG z I q w
      rw [hV, hW]
      ring
    simp only [Matrix.mul_apply, transpose_apply, hTerm, Finset.sum_add_distrib, Finset.sum_const,
      card_univ, hQ, nsmul_eq_mul, mul_one, Nat.cast_ofNat, hWeight, hCommon]
  have hBound : c < 7 := by
    have hc : c ≤ d v := Finset.card_le_card Finset.inter_subset_left
    have hd : d v ≤ 6 := oppositeColumnNeighbors_card_le_six G hG z I hI v
    omega
  change ((U + Tᵀ * (N⁻¹ * T)) v w - 12 -
      (oppositeDegreeFromTwoWindows G hG z i j k v : K) -
      (oppositeDegreeFromTwoWindows G hG z i j k w : K)).val = c
  rw [hGram, hValue, oppositeDegreeFromTwoWindows_eq G hG z i j k hij hik hjk v,
    oppositeDegreeFromTwoWindows_eq G hG z i j k hij hik hjk w]
  change ((12 + (d v : K) + (d w : K) + (c : K)) - 12 - (d v : K) - (d w : K)).val = c
  have h : 12 + (d v : K) + (d w : K) + (c : K) - 12 - (d v : K) - (d w : K) = (c : K) := by ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hBound]

/-- The exact adjacency margins, cast into a chosen coefficient ring. -/
def oppositeMarginsOverFromTwoWindows (F : Type*) [Semiring F] (i j k : Fin 7) :
    Matrix ((↥({i, j, k} : Finset (Fin 7))) × Bool) (↥(disjointExterior G z hG {i, j, k})) F :=
  of fun a w => (((-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val : ℕ) : F)

set_option maxHeartbeats 1000000 in
theorem oppositeMarginsOverFromTwoWindows_eq (F : Type*) [Semiring F]
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let A := (G.adjMatrix F).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
    oppositeMarginsOverFromTwoWindows G hG z F i j k = oppositeIncidenceOver G hG z F I * A := by
  intro I Q S
  dsimp only
  let B := oppositeIncidenceOver G hG z F I
  let A := (G.adjMatrix F).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
  ext a w
  change I × Bool at a
  change ↥S at w
  change (((-4 - oppositeLabelSumsFromTwoWindows G hG z i j k a w).val : ℕ) : F) =
    ∑ q : Q, B a q * A q w
  have hTerm (q : Q) : B a q * A q w =
      if selectedLabel G hG z I a ∈ labelsAt G z q.val.val ∧ G.Adj q.val.val w.val.val then 1 else 0 := by
    by_cases hl : selectedLabel G hG z I a ∈ labelsAt G z q.val.val <;>
      by_cases ha : G.Adj q.val.val w.val.val <;>
      simp [B, oppositeIncidenceOver, A, SimpleGraph.adjMatrix_apply, hl, ha]
  rw [oppositeMarginFromTwoWindows_eq G hG z i j k hij hik hjk a w]
  simp only [hTerm, Finset.sum_boole]
  rfl

theorem oppositeAdjacencyGramOverFromTwoWindows_eq (F : Type*) [Semiring F]
    (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let A := (G.adjMatrix F).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
    (oppositeIntegralGramFromTwoWindows G hG z i j k).map (fun n => (n : F)) = Aᵀ * A := by
  dsimp only
  ext v w
  change (oppositeIntegralGramFromTwoWindows G hG z i j k v w : F) = _
  rw [oppositeIntegralGramFromTwoWindows_eq G hG z i j k hij hik hjk v w]
  exact (sum_opposite_adjacency_product (F := F) G hG z {i, j, k} v w).symm

/-- The label matrix of the opposite block with rational entries. -/
abbrev rationalOppositeIncidence (I : Finset (Fin 7)) :
    Matrix (I × Bool) (↥(oppositeRows G hG z I)) ℚ :=
  oppositeIncidenceOver G hG z ℚ I

/-- The exact augmented Gram of six label columns and the twenty-four
opposite adjacency columns, constructed from the visible data. -/
def oppositeRationalGramFromTwoWindows (i j k : Fin 7) :
    Matrix ((↥({i, j, k} : Finset (Fin 7))) × Bool ⊕ ↥(disjointExterior G z hG {i, j, k}))
      ((↥({i, j, k} : Finset (Fin 7))) × Bool ⊕ ↥(disjointExterior G z hG {i, j, k})) ℚ :=
  let I : Finset (Fin 7) := {i, j, k}
  let B := rationalOppositeIncidence G hG z I
  let T := oppositeMarginsOverFromTwoWindows G hG z ℚ i j k
  fromBlocks (B * Bᵀ) T Tᵀ ((oppositeIntegralGramFromTwoWindows G hG z i j k).map fun n => (n : ℚ))

set_option maxHeartbeats 1000000 in
theorem oppositeRationalGramFromTwoWindows_factorization (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let A := (G.adjMatrix ℚ).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
    let Y := fromCols (rationalOppositeIncidence G hG z I)ᵀ A
    oppositeRationalGramFromTwoWindows G hG z i j k = Yᵀ * Y := by
  intro I Q S
  dsimp only
  let B := rationalOppositeIncidence G hG z I
  let T := oppositeMarginsOverFromTwoWindows G hG z ℚ i j k
  let A := (G.adjMatrix ℚ).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
  let U := (oppositeIntegralGramFromTwoWindows G hG z i j k).map (fun n => (n : ℚ))
  have hT : T = B * A := oppositeMarginsOverFromTwoWindows_eq G hG z ℚ i j k hij hik hjk
  have hU : U = Aᵀ * A := oppositeAdjacencyGramOverFromTwoWindows_eq G hG z ℚ i j k hij hik hjk
  change fromBlocks (B * Bᵀ) T Tᵀ U = (fromCols Bᵀ A)ᵀ * fromCols Bᵀ A
  rw [hT, hU, transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, transpose_mul]

theorem oppositeRationalGramFromTwoWindows_psd_rank (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let M := oppositeRationalGramFromTwoWindows G hG z i j k
    M.PosSemidef ∧ M.rank ≤ 12 := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let S := disjointExterior G z hG I
  let A := (G.adjMatrix ℚ).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
  let Y := fromCols (rationalOppositeIncidence G hG z I)ᵀ A
  have h : oppositeRationalGramFromTwoWindows G hG z i j k = Yᵀ * Y :=
    oppositeRationalGramFromTwoWindows_factorization G hG z i j k hij hik hjk
  rw [h]
  constructor
  · simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  · have hCard : Fintype.card (↥Q) = 12 := by
      rw [Fintype.card_coe]
      exact card_three_triangle_opposite G hG z i j k hij hik hjk
    exact (rank_mul_le_right Yᵀ Y).trans ((rank_le_card_height Y).trans_eq hCard)

end

end FloodAsymmetryOppositeCompletion

end

section

/-!
# A short opposite response forces an extra window equation

The recovered integral Gram and margins determine the squared norm and
label sums of an opposite response. A short nonzero balanced response
cannot have all coordinates divisible by seven.
-/

namespace FloodAsymmetryOppositeNorm

open Matrix Finset Module
open FloodAsymmetrySharedTriangles FloodAsymmetryKernelLift FloodAsymmetryExteriorOperator
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryThreeTriangles
open FloodAsymmetryOppositeCut FloodAsymmetryBalancedWindows FloodAsymmetryOppositeGram
open FloodAsymmetryOppositeCompletion
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem sqNorm_ge_four_of_incidence_kernel {R Q : Type*} [Fintype Q]
    (B : Matrix R Q ℤ) (hColumns : Function.Injective fun q => fun a => B a q)
    (x : Q → ℤ) (hx : x ≠ 0) (hSum : (∑ q, x q) = 0) (hB : B *ᵥ x = 0) :
    4 ≤ x ⬝ᵥ x := by
  classical
  by_contra! hShort
  have hEntry (q : Q) : x q = -1 ∨ x q = 0 ∨ x q = 1 := by
    have hSq : x q * x q ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun t => x t * x t)
        (fun t _ => mul_self_nonneg (x t)) (mem_univ q)
    have hLower : -2 < x q := by
      by_contra! h
      have hProd := mul_nonneg (show 0 ≤ -x q - 2 by omega) (show 0 ≤ -x q + 2 by omega)
      nlinarith
    have hUpper : x q < 2 := by
      by_contra! h
      have hProd := mul_nonneg (show 0 ≤ x q - 2 by omega) (show 0 ≤ x q + 2 by omega)
      nlinarith
    omega
  let P := univ.filter fun q : Q => x q = 1
  let N := univ.filter fun q : Q => x q = -1
  have hSignal (q : Q) : x q = (if x q = 1 then 1 else 0) - (if x q = -1 then 1 else 0) := by
    rcases hEntry q with h | h | h <;> simp [h]
  have hSquare (q : Q) : x q * x q = (if x q = 1 then 1 else 0) + (if x q = -1 then 1 else 0) := by
    rcases hEntry q with h | h | h <;> simp [h]
  have hSignalSum : (∑ q, x q) = (P.card : ℤ) - (N.card : ℤ) := by
    calc
      _ = ∑ q, ((if x q = 1 then 1 else 0) - (if x q = -1 then 1 else 0) : ℤ) :=
        Finset.sum_congr rfl fun q _ => hSignal q
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_boole, P, N]
  have hCounts : (P.card : ℤ) - (N.card : ℤ) = 0 := by
    exact hSignalSum.symm.trans hSum
  have hSmall : (P.card : ℤ) + (N.card : ℤ) < 4 := by
    simpa only [dotProduct, hSquare, Finset.sum_add_distrib, Finset.sum_boole, P, N] using hShort
  have hNonempty : P.card ≠ 0 := by
    intro hEmpty
    have hN : N.card = 0 := by omega
    apply hx
    funext q
    have hPq : x q ≠ 1 := fun h => by
      have : q ∈ P := mem_filter.mpr ⟨mem_univ _, h⟩
      simp [Finset.card_eq_zero.mp hEmpty] at this
    have hNq : x q ≠ -1 := fun h => by
      have : q ∈ N := mem_filter.mpr ⟨mem_univ _, h⟩
      simp [Finset.card_eq_zero.mp hN] at this
    exact (hEntry q).resolve_left hNq |>.resolve_right hPq
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp (show N.card = 1 by omega)
  have hpVal : x p = 1 := (mem_filter.mp (show p ∈ P by simp [hp])).2
  have hnVal : x n = -1 := (mem_filter.mp (show n ∈ N by simp [hn])).2
  have hColumnsEq : (fun a => B a p) = fun a => B a n := by
    funext a
    have hRow := congrFun hB a
    change (∑ q, B a q * x q) = 0 at hRow
    have hTerms : (∑ q, B a q * x q) =
        ∑ q, ((if x q = 1 then B a q else 0) - (if x q = -1 then B a q else 0)) := by
      apply Finset.sum_congr rfl
      intro q _
      nth_rw 1 [hSignal q]
      simp only [mul_sub, mul_ite, mul_one, mul_zero]
    rw [hTerms, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hRow
    change (∑ q ∈ P, B a q) - (∑ q ∈ N, B a q) = 0 at hRow
    simpa only [hp, hn, Finset.sum_singleton, sub_eq_zero] using hRow
  rw [hColumns hColumnsEq, hnVal] at hpVal
  norm_num at hpVal

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V)

private theorem oppositeIncidence_columns_injective (I : Finset (Fin 7)) :
    Function.Injective fun q : ↥(oppositeRows G hG z I) =>
      fun a : I × Bool => oppositeIncidenceOver G hG z ℤ I a q := by
  intro q r h
  apply Subtype.ext
  apply labelsAt_injective G z hG
  ext u
  have hMem (a : I × Bool) :
      selectedLabel G hG z I a ∈ labelsAt G z q.val.val ↔
        selectedLabel G hG z I a ∈ labelsAt G z r.val.val := by
    have hEntry := congrFun h a
    by_cases hq : selectedLabel G hG z I a ∈ labelsAt G z q.val.val <;>
      by_cases hr : selectedLabel G hG z I a ∈ labelsAt G z r.val.val <;>
      simp_all [oppositeIncidenceOver]
  constructor
  · intro hu
    obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I q u hu
    exact (hMem a).mp hu
  · intro hu
    obtain ⟨a, rfl⟩ := exists_selectedLabel_of_mem_opposite G hG z I r u hu
    exact (hMem a).mpr hu

private theorem sum_zero_of_incidence_kernel (I : Finset (Fin 7))
    (x : ↥(oppositeRows G hG z I) → ℤ) (hx : oppositeIncidenceOver G hG z ℤ I *ᵥ x = 0) :
    (∑ q, x q) = 0 := by
  let B := oppositeIncidenceOver G hG z ℤ I
  have hSum : (2 : ℤ) * (∑ q, x q) = ∑ a : I × Bool, (B *ᵥ x) a := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [← Finset.sum_mul, show ∀ q, (∑ a, B a q) = 2 from
      oppositeIncidenceOver_column_sum G hG z ℤ I]
  simp only [show B *ᵥ x = 0 from hx, Pi.zero_apply, Finset.sum_const_zero] at hSum
  omega

/-- The squared norm of an integral response, computed without seeing
the entries of the opposite adjacency block. -/
def oppositeNormFromTwoWindows (i j k : Fin 7)
    (x : ↥(disjointExterior G z hG {i, j, k}) → ℤ) : ℤ :=
  x ⬝ᵥ ((oppositeIntegralGramFromTwoWindows G hG z i j k).map (fun n => (n : ℤ)) *ᵥ x)

theorem oppositeNormFromTwoWindows_eq (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → ℤ) :
    let I : Finset (Fin 7) := {i, j, k}
    let Q := oppositeRows G hG z I
    let S := disjointExterior G z hG I
    let A := (G.adjMatrix ℤ).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
    oppositeNormFromTwoWindows G hG z i j k x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  dsimp only
  rw [oppositeNormFromTwoWindows, oppositeAdjacencyGramOverFromTwoWindows_eq G hG z ℤ i j k hij hik hjk]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

set_option maxHeartbeats 1200000 in
/-- A nonzero response of squared norm below 196 with zero integral
label sums cannot vanish modulo seven. -/
theorem oppositeAdjacency_mulVec_ne_zero_of_short_norm (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → ℤ)
    (hMargin : oppositeMarginsOverFromTwoWindows G hG z ℤ i j k *ᵥ x = 0)
    (hPos : 0 < oppositeNormFromTwoWindows G hG z i j k x)
    (hShort : oppositeNormFromTwoWindows G hG z i j k x < 196) :
    oppositeAdjacency G hG z {i, j, k} *ᵥ (fun w => (x w : K)) ≠ 0 := by
  intro hZero
  let I : Finset (Fin 7) := {i, j, k}
  let Q := oppositeRows G hG z I
  let S := disjointExterior G z hG I
  let B := oppositeIncidenceOver G hG z ℤ I
  let A := (G.adjMatrix ℤ).submatrix (fun q : Q => q.val.val) (fun w : S => w.val.val)
  let y := A *ᵥ x
  have hCast : A.map (Int.castRingHom K) = oppositeAdjacency G hG z I := by
    ext q w
    change ((G.adjMatrix ℤ q.val.val w.val.val : ℤ) : K) = G.adjMatrix K q.val.val w.val.val
    by_cases he : G.Adj q.val.val w.val.val <;> simp [SimpleGraph.adjMatrix_apply, he]
  have hDiv (q : Q) : (7 : ℤ) ∣ y q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    have h := RingHom.map_mulVec (Int.castRingHom K) A x q
    rw [hCast] at h
    exact h.trans (congrFun hZero q)
  choose u hu using hDiv
  have hY : y = (7 : ℤ) • u := funext hu
  have hBy : B *ᵥ y = 0 := by
    rw [oppositeMarginsOverFromTwoWindows_eq G hG z ℤ i j k hij hik hjk, ← mulVec_mulVec] at hMargin
    exact hMargin
  have hBu : B *ᵥ u = 0 := by
    rw [hY, mulVec_smul] at hBy
    funext a
    have h := congrFun hBy a
    change (7 : ℤ) * (B *ᵥ u) a = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hNorm : oppositeNormFromTwoWindows G hG z i j k x = 49 * (u ⬝ᵥ u) := by
    rw [oppositeNormFromTwoWindows_eq G hG z i j k hij hik hjk]
    change y ⬝ᵥ y = _
    rw [hY]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hNonzero : u ≠ 0 := by
    intro h
    rw [hNorm, h, zero_dotProduct, mul_zero] at hPos
    exact (lt_irrefl _ hPos)
  have hMin := sqNorm_ge_four_of_incidence_kernel B (oppositeIncidence_columns_injective G hG z I)
    u hNonzero (sum_zero_of_incidence_kernel G hG z I u hBu) hBu
  rw [hNorm] at hShort
  omega

/-- The short response gives a rank test expressed entirely through the
three windows and the exact norm and margins recovered from them. -/
theorem threeCorrectedWindows_short_opposite_rank_budget (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → ℤ)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ (fun w => (x w : K)) = 0)
    (hMargin : oppositeMarginsOverFromTwoWindows G hG z ℤ i j k *ᵥ x = 0)
    (hPos : 0 < oppositeNormFromTwoWindows G hG z i j k x)
    (hShort : oppositeNormFromTwoWindows G hG z i j k x < 196) :
    let S := disjointExterior G z hG {i, j, k}
    let W := disjointExterior G z hG {i, j}
    let C := threeCorrectedWindows G hG z i j k
    let t := (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank
    5 + t + 2 * (C.rank - (correctedExteriorOn G z W S).rank + 1) ≤ (seidel G).rank := by
  dsimp only
  let I : Finset (Fin 7) := {i, j, k}
  let C := threeCorrectedWindows G hG z i j k
  let L := (oppositeAdjacency G hG z I).mulVecLin.domRestrict C.mulVecLin.ker
  let w : C.mulVecLin.ker := ⟨fun v => (x v : K), LinearMap.mem_ker.mpr hx⟩
  have hL : L w ≠ 0 := oppositeAdjacency_mulVec_ne_zero_of_short_norm G hG z i j k hij hik hjk
    x hMargin hPos hShort
  have hRank : 1 ≤ finrank K L.range := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have hm := LinearMap.mem_range_self L w
    rw [he] at hm
    exact hL (by simpa using hm)
  have hBudget := threeCorrectedWindows_rank_budget G hG z i j k hij hik hjk
  dsimp only at hBudget
  dsimp only [L, C, I] at hRank
  omega

theorem seidel_rank_ge_37_of_short_opposite_response (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : ↥(disjointExterior G z hG {i, j, k}) → ℤ)
    (hx : threeCorrectedWindows G hG z i j k *ᵥ (fun w => (x w : K)) = 0)
    (hMargin : oppositeMarginsOverFromTwoWindows G hG z ℤ i j k *ᵥ x = 0)
    (hPos : 0 < oppositeNormFromTwoWindows G hG z i j k x)
    (hShort : oppositeNormFromTwoWindows G hG z i j k x < 196)
    (hWindow : 30 ≤ (exteriorMatrix G (twoFanTriangleRoots G hG z i j hij) (-1)).rank) :
    37 ≤ (seidel G).rank := by
  have h := threeCorrectedWindows_short_opposite_rank_budget G hG z i j k hij hik hjk
    x hx hMargin hPos hShort
  dsimp only at h
  omega

end

end FloodAsymmetryOppositeNorm

end
