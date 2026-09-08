/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodKernelStrike.lean — the KERNEL STRIKE: the lemma that killed both r = 8
survivors of the t = 6 flood quotient of srg(99,14,1,2).

Statement (kernel_strike): under the quotient identity
  D² + D = 6J + 12I − MᵀM
(the defining combinatorial equation of the t = 6 quotient, J acting as
J v = ⟨𝟙,v⟩ 𝟙), every v ⊥ 𝟙 sitting EXACTLY on the Rayleigh-3 line of D
(v ⬝ᵥ Dv = 3|v|²) is forced into the strict kernel structure:
  D v = 3 v   AND   M v = 0.

Engine: the ⊥𝟙 quadratic form of G′ = D² + D is EXACTLY 12|v|² − |Mv|²
(quotient_G_exact), while qG_split + Cauchy–Schwarz give
q_G(v) = |Dv|² + 3|v|² ≥ 9|v|² + 3|v|² = 12|v|². Squeeze: |Mv|² = 0 and
|Dv|² = 9|v|² exactly, so Cauchy–Schwarz holds with EQUALITY, and the
equality case (cs_eq) forces Dv collinear with v: Dv = 3v.

Self-contained: imports Mathlib only. Helper lemmas dot_expand,
dot_self_nonneg, qG_split, cs_dot are copied VERBATIM from the
already-verified FloodBridges.lean. Everything is stated over general n.
Zero sorry, zero new axioms.
-/

import Mathlib

open Matrix

namespace FloodKernelStrike

variable {n : ℕ}

/-! ### Helpers copied verbatim from FloodBridges.lean (already verified) -/

/-- Self-dot expansion on a two-vector combination. -/
theorem dot_expand (u w : Fin n → ℝ) (a b : ℝ) :
    (a • u + b • w) ⬝ᵥ (a • u + b • w)
      = a ^ 2 * (u ⬝ᵥ u) + 2 * (a * b) * (u ⬝ᵥ w) + b ^ 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
             smul_eq_mul, dotProduct_comm w u]
  ring

/-- Nonnegativity of the self dot product over ℝ. -/
theorem dot_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa [dotProduct] using
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

/-- v ⬝ᵥ (G *ᵥ v) = |Dv|² + v ⬝ᵥ (D *ᵥ v) for G = D² + D, D symmetric. -/
theorem qG_split (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((D * D + D) *ᵥ v)
      = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (D *ᵥ v) := by
  have hDe : Dᵀ = D := hD
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec]
  congr 1
  rw [dotProduct_mulVec]
  congr 1
  rw [← vecMul_transpose, hDe]

/-- Cauchy–Schwarz for the dot product. -/
theorem cs_dot (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, pow_two] using h

/-! ### Theorem 1: the Cauchy–Schwarz EQUALITY case forces collinearity -/

/-- Cauchy–Schwarz with equality: if (⟨u,v⟩)² = |u|²|v|² and u ≠ 0, then v is
the explicit multiple (⟨u,v⟩/|u|²) u of u. Constructive: the defect vector
w = |u|²·v − ⟨u,v⟩·u has |w|² = |u|²·(|u|²|v|² − ⟨u,v⟩²) = 0, so w = 0. -/
theorem cs_eq (u v : Fin n → ℝ) (hu : 0 < u ⬝ᵥ u)
    (heq : (u ⬝ᵥ v) ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    v = ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  have hne : u ⬝ᵥ u ≠ 0 := ne_of_gt hu
  -- the defect vector w := |u|² • v + (−⟨u,v⟩) • u has zero norm
  have hww : ((u ⬝ᵥ u) • v + (-(u ⬝ᵥ v)) • u) ⬝ᵥ
      ((u ⬝ᵥ u) • v + (-(u ⬝ᵥ v)) • u) = 0 := by
    rw [dot_expand v u (u ⬝ᵥ u) (-(u ⬝ᵥ v)), dotProduct_comm v u]
    linear_combination (-(u ⬝ᵥ u)) * heq
  have hw0 : (u ⬝ᵥ u) • v + (-(u ⬝ᵥ v)) • u = 0 :=
    dotProduct_self_eq_zero.mp hww
  rw [neg_smul] at hw0
  have hkey : (u ⬝ᵥ u) • v = (u ⬝ᵥ v) • u := add_neg_eq_zero.mp hw0
  funext i
  have h3 := congrFun hkey i
  simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination h3

/-! ### Theorem 2: the quotient identity gives the ⊥𝟙 form of G′ EXACTLY -/

/-- On 𝟙^⊥ the quotient identity D² + D = 6J + 12I − MᵀM gives the EXACT
value of the G′-form (not just the ≤ 12|v|² bound of
quotient_gives_G_bound): q_G(v) = 12|v|² − |Mv|². -/
theorem quotient_G_exact {k : ℕ}
    (D J : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin k) (Fin n) ℝ)
    (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M)
    (v : Fin n → ℝ) (hv : ones ⬝ᵥ v = 0) :
    v ⬝ᵥ ((D * D + D) *ᵥ v) = 12 * (v ⬝ᵥ v) - (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  have hMv : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hquot, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hJ v, hv]
  rw [dotProduct_sub, dotProduct_add]
  simp only [zero_smul, smul_zero, dotProduct_smul, smul_eq_mul, one_mulVec,
             dotProduct_zero, zero_add]
  linarith [hMv]

/-! ### Theorem 3: THE KERNEL STRIKE -/

/-- THE KERNEL STRIKE. Under the quotient identity, a vector v ⊥ 𝟙 sitting
exactly on the Rayleigh-3 line of D (v ⬝ᵥ Dv = 3|v|²) is forced into the
kernel structure: D v = 3 v AND M v = 0. The squeeze: qG_split +
Cauchy–Schwarz give q_G(v) ≥ 12|v|², quotient_G_exact gives
q_G(v) = 12|v|² − |Mv|²; hence |Mv|² = 0 and |Dv|² = 9|v|² exactly, and the
Cauchy–Schwarz equality case (cs_eq) forces Dv = 3v. -/
theorem kernel_strike {k : ℕ}
    (D J : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin k) (Fin n) ℝ)
    (hD : D.IsSymm) (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M)
    (v : Fin n → ℝ) (hv1 : ones ⬝ᵥ v = 0)
    (hv3 : v ⬝ᵥ (D *ᵥ v) = 3 * (v ⬝ᵥ v)) :
    D *ᵥ v = (3 : ℝ) • v ∧ M *ᵥ v = 0 := by
  rcases eq_or_lt_of_le (dot_self_nonneg v) with h0 | hs
  · -- degenerate case v = 0: both conclusions trivial
    have hv0 : v = 0 := dotProduct_self_eq_zero.mp h0.symm
    subst hv0
    exact ⟨by simp, by simp⟩
  · have hne : v ⬝ᵥ v ≠ 0 := ne_of_gt hs
    have hexact := quotient_G_exact D J M ones hJ hquot v hv1
    have hsplit := qG_split D hD v
    have hcs := cs_dot v (D *ᵥ v)
    -- Cauchy–Schwarz + hv3: |Dv|² ≥ 9|v|²
    have h9 : 9 * (v ⬝ᵥ v) ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
      rw [hv3] at hcs
      nlinarith [hcs, hs]
    -- the squeeze: |Mv|² = 12|v|² − q_G(v) = 12|v|² − (|Dv|² + 3|v|²) ≤ 0
    have hMnn := dot_self_nonneg (M *ᵥ v)
    have hM0 : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      linarith [hexact, hsplit, h9, hv3, hMnn]
    have hMz : M *ᵥ v = 0 := dotProduct_self_eq_zero.mp hM0
    -- hence |Dv|² = 9|v|² exactly
    have h9e : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = 9 * (v ⬝ᵥ v) := by
      linarith [hexact, hsplit, hv3, hM0]
    -- Cauchy–Schwarz equality: Dv is collinear with v, coefficient 3
    have hcseq : D *ᵥ v = ((v ⬝ᵥ (D *ᵥ v)) / (v ⬝ᵥ v)) • v := by
      apply cs_eq v (D *ᵥ v) hs
      rw [hv3, h9e]; ring
    refine ⟨?_, hMz⟩
    rw [hcseq, hv3, mul_div_assoc, div_self hne, mul_one]

end FloodKernelStrike
