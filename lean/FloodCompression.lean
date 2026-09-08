/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodCompression.lean — THE GENERAL COMPRESSION LAW for the t = 6 flood
quotient of a putative srg(99, 14, 1, 2).

X-form: qs(v) = v ⬝ᵥ (D *ᵥ v) − 3|v|² (quadratic form of D − 3I), and
bls(u,w) = u ⬝ᵥ (D *ᵥ w) − 3⟨u,w⟩ its bilinear form. Under the quotient
bound (⊥𝟙 vectors obey the Rayleigh-12 bound for G′ = D² + D):

1. `pd_span_impossible` — pair form of "no 2-dimensional positive-definite
   subspace for D − 3I": no u, w with qs(u) > 0, qs(w) > 0 and
   qs(u)·qs(w) > bls(u,w)².
2. `schur_extract` — pure ℝ algebra (no matrices): a 3×3 symmetric form
   with A > 0 and negative determinant restricts to a positive-definite
   2-plane. Constructive Schur complement, division-free (the second
   witness vector is scaled by A).
3. `det3_nonneg` — THE CONSUMABLE TRIPLE DETERMINANT LAW: for any three
   vectors u₁, u₂, u₃ with qs(u₁) > 0,
     det₃(qs u₁, qs u₂, qs u₃, bls u₁u₂, bls u₁u₃, bls u₂u₃) ≥ 0.
   Equivalently: no compressed 3×3 block of D − 3I has two positive
   eigenvalues.
4. `det3_nonneg_from_quotient` — composed with the quotient identity
   D² + D = 6J + 12I − MᵀM as the sole mathematical input.

Self-contained: imports Mathlib only. The engine (q, bl, bl_comm,
q_expand, dot_expand, dot_self_nonneg, qG_split, cs_dot, high_vector_G,
entanglement_unconditional, quotient_gives_G_bound) is copied VERBATIM
from FloodBridges.lean, re-homed in namespace FloodCompression.
-/

import Mathlib

open Matrix

namespace FloodCompression

variable {n : ℕ}

/-! ### Verbatim engine from FloodBridges.lean -/

/-- Quadratic form of a matrix. -/
def q (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (X *ᵥ v)

/-- Bilinear form of a matrix. -/
def bl (X : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) : ℝ := u ⬝ᵥ (X *ᵥ w)

/-- Symmetry of the bilinear form for symmetric X. -/
theorem bl_comm (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (u w : Fin n → ℝ) : bl X u w = bl X w u := by
  have hXe : Xᵀ = X := hX
  unfold bl
  rw [dotProduct_mulVec, ← hXe, vecMul_transpose, dotProduct_comm, hXe]

/-- Expansion of the quadratic form on a 2-dim combination. -/
theorem q_expand (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (u w : Fin n → ℝ) (a b : ℝ) :
    q X (a • u + b • w)
      = a ^ 2 * q X u + 2 * (a * b) * bl X u w + b ^ 2 * q X w := by
  have hsym : w ⬝ᵥ (X *ᵥ u) = u ⬝ᵥ (X *ᵥ w) := bl_comm X hX w u
  unfold q bl
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
             dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsym]
  ring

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

/-- The lift: a vector strictly above the Rayleigh-3 line for D sits strictly
above the Rayleigh-12 line for G = D² + D. Pure Cauchy–Schwarz. -/
theorem high_vector_G (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) (hs : 0 < v ⬝ᵥ v)
    (hv : 3 * (v ⬝ᵥ v) < v ⬝ᵥ (D *ᵥ v)) :
    12 * (v ⬝ᵥ v) < v ⬝ᵥ ((D * D + D) *ᵥ v) := by
  rw [qG_split D hD v]
  have hcs : (v ⬝ᵥ (D *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ v) * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) :=
    cs_dot v (D *ᵥ v)
  nlinarith [hcs, hs, hv, sq_nonneg (v ⬝ᵥ (D *ᵥ v) - 3 * (v ⬝ᵥ v)),
             sq_nonneg (v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v))]

/-- THE UNCONDITIONAL ENTANGLEMENT THEOREM (verbatim from FloodBridges). -/
theorem entanglement_unconditional
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (u w : Fin n → ℝ)
    (hu : 3 * (u ⬝ᵥ u) < u ⬝ᵥ (D *ᵥ u)) :
    (u ⬝ᵥ (D *ᵥ u) - 3 * (u ⬝ᵥ u)) * (w ⬝ᵥ (D *ᵥ w) - 3 * (w ⬝ᵥ w))
      ≤ (u ⬝ᵥ (D *ᵥ w) - 3 * (u ⬝ᵥ w)) ^ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  set A := u ⬝ᵥ (D *ᵥ u) - 3 * (u ⬝ᵥ u) with hA
  set B := u ⬝ᵥ (D *ᵥ w) - 3 * (u ⬝ᵥ w) with hB
  set C := w ⬝ᵥ (D *ᵥ w) - 3 * (w ⬝ᵥ w) with hC
  have hApos : 0 < A := by rw [hA]; linarith
  have hdet : B ^ 2 < A * C := hcon
  have hexp : ∀ a b : ℝ,
      (a • u + b • w) ⬝ᵥ (D *ᵥ (a • u + b • w))
        - 3 * ((a • u + b • w) ⬝ᵥ (a • u + b • w))
      = a ^ 2 * A + 2 * (a * b) * B + b ^ 2 * C := by
    intro a b
    have h1 := q_expand D hD u w a b
    have h2 := dot_expand u w a b
    unfold q bl at h1
    rw [h1, h2, hA, hB, hC]; ring
  have hpt : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      0 < a ^ 2 * A + 2 * (a * b) * B + b ^ 2 * C := by
    intro a b hab
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      have ha : a ≠ 0 := by tauto
      have ha2 : 0 < a ^ 2 := by positivity
      nlinarith
    · have hb2 : 0 < b ^ 2 := by positivity
      nlinarith [sq_nonneg (a * A + b * B), mul_pos hb2 (sub_pos.mpr hdet)]
  -- the ⊥𝟙 witness in span(u, w)
  set a0 := ones ⬝ᵥ w with ha0
  set b0 := -(ones ⬝ᵥ u) with hb0
  by_cases hz : a0 = 0 ∧ b0 = 0
  · -- u itself is ⊥ ones
    have hu1 : ones ⬝ᵥ u = 0 := by
      have := hz.2; rw [hb0] at this; linarith
    have hnn := dot_self_nonneg u
    have hs : 0 < u ⬝ᵥ u := by
      rcases eq_or_lt_of_le hnn with h0 | h; swap; · exact h
      exfalso
      have hu0 : u = 0 := dotProduct_self_eq_zero.mp h0.symm
      rw [hu0] at hA
      simp at hA
      rw [hA] at hApos
      exact lt_irrefl 0 hApos
    exact absurd (hG u hu1) (not_le.mpr (high_vector_G D hD u hs hu))
  · have hab : a0 ≠ 0 ∨ b0 ≠ 0 := by tauto
    have hperp : ones ⬝ᵥ (a0 • u + b0 • w) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [ha0, hb0]; ring
    have hqpos : 0 < (a0 • u + b0 • w) ⬝ᵥ (D *ᵥ (a0 • u + b0 • w))
        - 3 * ((a0 • u + b0 • w) ⬝ᵥ (a0 • u + b0 • w)) := by
      rw [hexp a0 b0]; exact hpt a0 b0 hab
    have hnn := dot_self_nonneg (a0 • u + b0 • w)
    have hs0 : 0 < (a0 • u + b0 • w) ⬝ᵥ (a0 • u + b0 • w) := by
      rcases eq_or_lt_of_le hnn with h0 | h; swap; · exact h
      exfalso
      have hv0 : (a0 • u + b0 • w) = 0 := dotProduct_self_eq_zero.mp h0.symm
      rw [hv0] at hqpos
      simp at hqpos
    have h3 : 3 * ((a0 • u + b0 • w) ⬝ᵥ (a0 • u + b0 • w))
        < (a0 • u + b0 • w) ⬝ᵥ (D *ᵥ (a0 • u + b0 • w)) := by linarith
    exact absurd (hG _ hperp)
      (not_le.mpr (high_vector_G D hD _ hs0 h3))

/-- The ⊥𝟙 bound follows from the quotient identity
D² + D = 6J + 12I − MᵀM (verbatim from FloodBridges). -/
theorem quotient_gives_G_bound
    (D M J : Matrix (Fin n) (Fin n) ℝ) (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M) :
    ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
      v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v) := by
  intro v hv
  have hMv : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hMnn : 0 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := dot_self_nonneg _
  rw [hquot, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hJ v, hv]
  rw [dotProduct_sub, dotProduct_add]
  simp only [zero_smul, smul_zero, dotProduct_smul, smul_eq_mul, one_mulVec,
             dotProduct_zero, zero_add]
  have : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) ≥ 0 := hMv ▸ hMnn
  linarith

/-! ### The compression forms: shifted quadratic/bilinear form of D − 3I -/

/-- The X-form: quadratic form of D − 3I. -/
def qs (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  q D v - 3 * (v ⬝ᵥ v)

/-- The shifted bilinear form of D − 3I. -/
def bls (D : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) : ℝ :=
  bl D u w - 3 * (u ⬝ᵥ w)

/-- The 3×3 compressed quadratic form with Gram data
(A, B, C) on the diagonal and (P, Q, R) off it. -/
def F3 (A B C P Q R x y z : ℝ) : ℝ :=
  A * x ^ 2 + B * y ^ 2 + C * z ^ 2
    + 2 * P * (x * y) + 2 * Q * (x * z) + 2 * R * (y * z)

/-- The polarized cross form of `F3` on two coordinate triples. -/
def G3 (A B C P Q R x1 y1 z1 x2 y2 z2 : ℝ) : ℝ :=
  A * (x1 * x2) + B * (y1 * y2) + C * (z1 * z2)
    + P * (x1 * y2 + x2 * y1) + Q * (x1 * z2 + x2 * z1)
    + R * (y1 * z2 + y2 * z1)

/-- Determinant of the symmetric 3×3 matrix [[a,p,q],[p,b,r],[q,r,c]]. -/
def det3 (a b c p q r : ℝ) : ℝ :=
  a * (b * c - r ^ 2) - p * (p * c - r * q) + q * (p * r - b * q)

/-! ### THEOREM 1: no positive-definite 2-plane (pair form) -/

/-- THE COMPRESSION LAW, PAIR FORM. Under the quotient bound there are NO
two vectors u, w with qs(u) > 0, qs(w) > 0 and qs(u)·qs(w) > bls(u,w)²:
no 2-dimensional subspace on which D − 3I is positive definite. -/
theorem pd_span_impossible
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v)) :
    ¬ ∃ u w : Fin n → ℝ,
        0 < qs D u ∧ 0 < qs D w ∧ (bls D u w) ^ 2 < qs D u * qs D w := by
  rintro ⟨u, w, hu, hw, hlt⟩
  have hu' : 3 * (u ⬝ᵥ u) < u ⬝ᵥ (D *ᵥ u) := by
    have h0 : 0 < u ⬝ᵥ (D *ᵥ u) - 3 * (u ⬝ᵥ u) := hu
    linarith
  have h := entanglement_unconditional D hD ones hG u w hu'
  have h' : qs D u * qs D w ≤ (bls D u w) ^ 2 := h
  linarith

/-! ### THEOREM 2: constructive Schur extraction (pure ℝ algebra) -/

/-- An indefinite binary quadratic form (negative 2×2 determinant) takes a
positive value at an explicit real point. -/
theorem indefinite_2x2_pos_value (B' C' R' : ℝ)
    (h : B' * C' - R' ^ 2 < 0) :
    ∃ y z : ℝ, 0 < B' * y ^ 2 + 2 * R' * (y * z) + C' * z ^ 2 := by
  by_cases hB : 0 < B'
  · exact ⟨1, 0, by nlinarith⟩
  by_cases hC : 0 < C'
  · exact ⟨0, 1, by nlinarith⟩
  rw [not_lt] at hB hC
  -- both diagonal entries ≤ 0, so the off-diagonal carries the positivity
  have hR2 : 0 < R' ^ 2 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hB) (neg_nonneg.mpr hC)]
  rcases hC.lt_or_eq with hClt | hCeq
  · -- C' < 0: the (scaled) vertex point (R'·C', −R'²)
    exact ⟨R' * C', -(R' ^ 2),
      by nlinarith [mul_pos hR2 (mul_pos_of_neg_of_neg hClt h)]⟩
  · -- C' = 0: the linear term dominates at (R', 1 − B')
    refine ⟨R', 1 - B', ?_⟩
    rw [← hCeq]
    nlinarith [hR2, mul_nonneg (neg_nonneg.mpr hB) hR2.le]

/-- SCHUR EXTRACTION. A 3×3 symmetric quadratic form
F(x,y,z) = Ax² + By² + Cz² + 2Pxy + 2Qxz + 2Ryz with A > 0 and negative
determinant restricts to a positive-definite 2-plane: there are two explicit
real coordinate triples with F₁ > 0, F₂ > 0 and F₁·F₂ > G₁₂².
Constructive and division-free: vector 1 is (1,0,0); vector 2 is the
A-scaled square-completion point (−(Py₀+Qz₀), Ay₀, Az₀), where (y₀,z₀) is
a positive point of the (A-scaled) Schur complement, which is indefinite
because (AB−P²)(AC−Q²) − (AR−PQ)² = A·det₃ < 0. The cross form G₁₂
vanishes identically by construction. -/
theorem schur_extract (A B C P Q R : ℝ) (hA : 0 < A)
    (hdet : det3 A B C P Q R < 0) :
    ∃ x1 y1 z1 x2 y2 z2 : ℝ,
      0 < F3 A B C P Q R x1 y1 z1 ∧
      0 < F3 A B C P Q R x2 y2 z2 ∧
      (G3 A B C P Q R x1 y1 z1 x2 y2 z2) ^ 2
        < F3 A B C P Q R x1 y1 z1 * F3 A B C P Q R x2 y2 z2 := by
  have hdet' : (A * B - P ^ 2) * (A * C - Q ^ 2) - (A * R - P * Q) ^ 2 < 0 := by
    have hkey : (A * B - P ^ 2) * (A * C - Q ^ 2) - (A * R - P * Q) ^ 2
        = A * det3 A B C P Q R := by
      simp only [det3]; ring
    rw [hkey]
    exact mul_neg_of_pos_of_neg hA hdet
  obtain ⟨y0, z0, hS⟩ := indefinite_2x2_pos_value _ _ _ hdet'
  refine ⟨1, 0, 0, -(P * y0 + Q * z0), A * y0, A * z0, ?_, ?_, ?_⟩
  · have e1 : F3 A B C P Q R 1 0 0 = A := by simp only [F3]; ring
    rw [e1]; exact hA
  · have e2 : F3 A B C P Q R (-(P * y0 + Q * z0)) (A * y0) (A * z0)
        = A * ((A * B - P ^ 2) * y0 ^ 2 + 2 * (A * R - P * Q) * (y0 * z0)
            + (A * C - Q ^ 2) * z0 ^ 2) := by
      simp only [F3]; ring
    rw [e2]
    exact mul_pos hA hS
  · have e1 : F3 A B C P Q R 1 0 0 = A := by simp only [F3]; ring
    have e2 : F3 A B C P Q R (-(P * y0 + Q * z0)) (A * y0) (A * z0)
        = A * ((A * B - P ^ 2) * y0 ^ 2 + 2 * (A * R - P * Q) * (y0 * z0)
            + (A * C - Q ^ 2) * z0 ^ 2) := by
      simp only [F3]; ring
    have e3 : G3 A B C P Q R 1 0 0 (-(P * y0 + Q * z0)) (A * y0) (A * z0)
        = 0 := by
      simp only [G3]; ring
    rw [e1, e2, e3]
    nlinarith [mul_pos hA (mul_pos hA hS)]

/-! ### The 3-vector expansion (analogous to q_expand) -/

/-- Expansion of the shifted bilinear form on two 3-dim combinations: the
compressed form is exactly `G3` of the six Gram numbers. -/
theorem bls_expand3 (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (u1 u2 u3 : Fin n → ℝ) (x1 y1 z1 x2 y2 z2 : ℝ) :
    bls D (x1 • u1 + y1 • u2 + z1 • u3) (x2 • u1 + y2 • u2 + z2 • u3)
      = G3 (qs D u1) (qs D u2) (qs D u3)
           (bls D u1 u2) (bls D u1 u3) (bls D u2 u3) x1 y1 z1 x2 y2 z2 := by
  have hsym21 : u2 ⬝ᵥ (D *ᵥ u1) = u1 ⬝ᵥ (D *ᵥ u2) := bl_comm D hD u2 u1
  have hsym31 : u3 ⬝ᵥ (D *ᵥ u1) = u1 ⬝ᵥ (D *ᵥ u3) := bl_comm D hD u3 u1
  have hsym32 : u3 ⬝ᵥ (D *ᵥ u2) = u2 ⬝ᵥ (D *ᵥ u3) := bl_comm D hD u3 u2
  have hd21 : u2 ⬝ᵥ u1 = u1 ⬝ᵥ u2 := dotProduct_comm u2 u1
  have hd31 : u3 ⬝ᵥ u1 = u1 ⬝ᵥ u3 := dotProduct_comm u3 u1
  have hd32 : u3 ⬝ᵥ u2 = u2 ⬝ᵥ u3 := dotProduct_comm u3 u2
  simp only [bls, qs, q, bl, G3, mulVec_add, mulVec_smul, dotProduct_add,
             add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
             hsym21, hsym31, hsym32, hd21, hd31, hd32]
  ring

/-- Expansion of the X-form on a 3-dim combination: the value at the
coordinate triple (x, y, z) is exactly `F3` of the six Gram numbers. -/
theorem qs_expand3 (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (u1 u2 u3 : Fin n → ℝ) (x y z : ℝ) :
    qs D (x • u1 + y • u2 + z • u3)
      = F3 (qs D u1) (qs D u2) (qs D u3)
           (bls D u1 u2) (bls D u1 u3) (bls D u2 u3) x y z := by
  have h := bls_expand3 D hD u1 u2 u3 x y z x y z
  have h2 : qs D (x • u1 + y • u2 + z • u3)
      = bls D (x • u1 + y • u2 + z • u3) (x • u1 + y • u2 + z • u3) := rfl
  rw [h2, h]
  simp only [G3, F3]
  ring

/-! ### THEOREM 3: the triple determinant law (the consumable) -/

/-- THE TRIPLE DETERMINANT LAW. Under the quotient bound, for any three
vectors u₁, u₂, u₃ with qs(u₁) > 0, the compressed 3×3 determinant is
nonnegative. Equivalently: no compressed 3×3 block of D − 3I has two
positive eigenvalues (a negative determinant with A > 0 would extract a
positive-definite 2-plane via `schur_extract`, contradicting
`entanglement_unconditional`). -/
theorem det3_nonneg
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (u1 u2 u3 : Fin n → ℝ) (h1 : 0 < qs D u1) :
    0 ≤ det3 (qs D u1) (qs D u2) (qs D u3)
        (bls D u1 u2) (bls D u1 u3) (bls D u2 u3) := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x1, y1, z1, x2, y2, z2, hF1, hF2, hcross⟩ :=
    schur_extract (qs D u1) (qs D u2) (qs D u3)
      (bls D u1 u2) (bls D u1 u3) (bls D u2 u3) h1 hcon
  have hq1 := qs_expand3 D hD u1 u2 u3 x1 y1 z1
  have hq2 := qs_expand3 D hD u1 u2 u3 x2 y2 z2
  have hbl := bls_expand3 D hD u1 u2 u3 x1 y1 z1 x2 y2 z2
  rw [← hq1] at hF1
  rw [← hq2] at hF2
  rw [← hq1, ← hq2, ← hbl] at hcross
  -- hF1, hF2 : the two combinations are strictly above the Rayleigh-3 line;
  -- hcross : they violate the pair bound — contradiction with entanglement.
  have hF1' : 0 < (x1 • u1 + y1 • u2 + z1 • u3)
        ⬝ᵥ (D *ᵥ (x1 • u1 + y1 • u2 + z1 • u3))
      - 3 * ((x1 • u1 + y1 • u2 + z1 • u3)
        ⬝ᵥ (x1 • u1 + y1 • u2 + z1 • u3)) := hF1
  have hu' : 3 * ((x1 • u1 + y1 • u2 + z1 • u3)
        ⬝ᵥ (x1 • u1 + y1 • u2 + z1 • u3))
      < (x1 • u1 + y1 • u2 + z1 • u3)
        ⬝ᵥ (D *ᵥ (x1 • u1 + y1 • u2 + z1 • u3)) := by linarith
  have hent := entanglement_unconditional D hD ones hG
      (x1 • u1 + y1 • u2 + z1 • u3) (x2 • u1 + y2 • u2 + z2 • u3) hu'
  have hent' : qs D (x1 • u1 + y1 • u2 + z1 • u3)
        * qs D (x2 • u1 + y2 • u2 + z2 • u3)
      ≤ (bls D (x1 • u1 + y1 • u2 + z1 • u3)
          (x2 • u1 + y2 • u2 + z2 • u3)) ^ 2 := hent
  linarith

/-- COMPOSED: the triple determinant law with the quotient identity
D² + D = 6J + 12I − MᵀM as the only mathematical input. -/
theorem det3_nonneg_from_quotient
    (D M J : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm) (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M)
    (u1 u2 u3 : Fin n → ℝ) (h1 : 0 < qs D u1) :
    0 ≤ det3 (qs D u1) (qs D u2) (qs D u3)
        (bls D u1 u2) (bls D u1 u3) (bls D u2 u3) :=
  det3_nonneg D hD ones (quotient_gives_G_bound D M J ones hJ hquot)
    u1 u2 u3 h1

end FloodCompression
