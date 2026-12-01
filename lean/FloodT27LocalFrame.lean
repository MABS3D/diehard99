/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodT27Arithmetic

/-!
# The local eight-frame in the t = 27 argument

The twelve roots attached to six disjoint neighbor pairs determine seven
orthonormal directions. An orthogonal norm-two root supplies the eighth.
This file constructs that frame from the root Gram entries; a frame or
coordinate expansion is not assumed. No graph configurations are enumerated.
-/

namespace FloodT27LocalFrame

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram entries of the twelve roots at a neighborhood consisting of six edges. -/
structure PairedGram (p q : Fin 6 → E) : Prop where
  pp : ∀ i j, ⟪p i, p j⟫_ℝ = if i = j then 2 else 1
  qq : ∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 2 else 1
  pq : ∀ i j, ⟪p i, q j⟫_ℝ = if i = j then 0 else 1

def center (p q : Fin 6 → E) : E := (1 / 2 : ℝ) • (p 0 + q 0)

def difference (p q : Fin 6 → E) (i : Fin 6) : E :=
  (1 / 2 : ℝ) • (p i - q i)

namespace PairedGram

variable {p q : Fin 6 → E} (h : PairedGram p q)

lemma qp (i j : Fin 6) : ⟪q i, p j⟫_ℝ = if i = j then 0 else 1 := by
  rw [real_inner_comm, h.pq]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- All six pair sums coincide, because their differences have zero squared norm. -/
theorem pair_sum (i : Fin 6) : p i + q i = p 0 + q 0 := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    h.pp, h.qq, h.pq, h.qp]
  by_cases hi : i = 0 <;> simp [hi, eq_comm]

theorem center_norm : ⟪center p q, center p q⟫_ℝ = 1 := by
  norm_num [center, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, h.pp, h.qq, h.pq, h.qp]

theorem center_difference (i : Fin 6) :
    ⟪center p q, difference p q i⟫_ℝ = 0 := by
  simp only [center, difference, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, h.pp, h.qq, h.pq, h.qp]
  by_cases hi : i = 0 <;> norm_num [hi, eq_comm]

theorem difference_inner (i j : Fin 6) :
    ⟪difference p q i, difference p q j⟫_ℝ = if i = j then 1 else 0 := by
  simp only [difference, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, h.pp, h.qq, h.pq, h.qp]
  by_cases hij : i = j <;> norm_num [hij]

theorem root_plus (i : Fin 6) : center p q + difference p q i = p i := by
  rw [center, ← h.pair_sum i, difference]
  module

theorem root_minus (i : Fin 6) : center p q - difference p q i = q i := by
  rw [center, ← h.pair_sum i, difference]
  module

end PairedGram

/-- The first direction is the pair center, the second the normalized vertex root. -/
def frame (p q : Fin 6 → E) (v : E) : Fin 2 ⊕ Fin 6 → E
  | Sum.inl k => if k = 0 then center p q else (Real.sqrt 2 / 2) • v
  | Sum.inr i => difference p q i

theorem frame_orthonormal (p q : Fin 6 → E) (h : PairedGram p q) (v : E)
    (hv : ⟪v, v⟫_ℝ = 2)
    (hvp : ∀ i, ⟪v, p i⟫_ℝ = 0) (hvq : ∀ i, ⟪v, q i⟫_ℝ = 0) :
    Orthonormal ℝ (frame p q v) := by
  have hvc : ⟪v, center p q⟫_ℝ = 0 := by
    simp [center, inner_smul_right, inner_add_right, hvp, hvq]
  have hcv : ⟪center p q, v⟫_ℝ = 0 := by rw [real_inner_comm, hvc]
  have hvd : ∀ i, ⟪v, difference p q i⟫_ℝ = 0 := by
    intro i
    simp [difference, inner_smul_right, inner_sub_right, hvp, hvq]
  have hdv : ∀ i, ⟪difference p q i, v⟫_ℝ = 0 := by
    intro i
    rw [real_inner_comm, hvd]
  have hdc : ∀ i, ⟪difference p q i, center p q⟫_ℝ = 0 := by
    intro i
    rw [real_inner_comm, h.center_difference]
  have hs : (Real.sqrt 2 / 2) * ((Real.sqrt 2 / 2) * 2) = 1 := by
    have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  rw [orthonormal_iff_ite]
  intro a b
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;>
      simp [frame, inner_smul_left, inner_smul_right, hv, h.center_norm, hvc, hcv, hs]
  · fin_cases a <;>
      simp [frame, inner_smul_left, h.center_difference, hvd]
  · fin_cases b <;>
      simp [frame, inner_smul_right, hdc, hdv]
  · simpa [frame] using h.difference_inner a b

/-- A thirteenth root orthogonal to the twelve paired roots rules out any
further norm-two root meeting it in one and the twelve roots in zero or one,
in dimension at most eight. The eight-frame is derived from Gram entries. -/
theorem no_extension [FiniteDimensional ℝ E]
    (p q : Fin 6 → E) (h : PairedGram p q) (v y : E)
    (hdim : Module.finrank ℝ E ≤ 8)
    (hv : ⟪v, v⟫_ℝ = 2)
    (hvp : ∀ i, ⟪v, p i⟫_ℝ = 0) (hvq : ∀ i, ⟪v, q i⟫_ℝ = 0)
    (hy : ⟪y, y⟫_ℝ = 2) (hvy : ⟪v, y⟫_ℝ = 1)
    (hyp : ∀ i, ⟪p i, y⟫_ℝ = 0 ∨ ⟪p i, y⟫_ℝ = 1)
    (hyq : ∀ i, ⟪q i, y⟫_ℝ = 0 ∨ ⟪q i, y⟫_ℝ = 1) : False := by
  apply FloodT27.local_orthonormal_frame_impossible (frame p q v)
    (frame_orthonormal p q h v hv hvp hvq) hdim y
  · simpa only [real_inner_self_eq_norm_sq] using hy
  · simp [frame, inner_smul_left, hvy]
  · simpa only [frame, if_pos rfl, h.root_plus] using hyp
  · simpa only [frame, if_pos rfl, h.root_minus] using hyq

end FloodT27LocalFrame
