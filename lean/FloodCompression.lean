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

The quadratic-form estimates below use the proofs in FloodBridges.
-/

import FloodBridges

open Matrix

namespace FloodCompression

variable {n : ℕ}

/-! ### Quadratic forms and bounds from FloodBridges -/

/-- Quadratic form of a matrix. -/
def q (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (X *ᵥ v)

/-- Bilinear form of a matrix. -/
def bl (X : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) : ℝ := u ⬝ᵥ (X *ᵥ w)

/-- Symmetry of the bilinear form for symmetric X. -/
theorem bl_comm (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (u w : Fin n → ℝ) : bl X u w = bl X w u :=
  FloodBridges.bl_comm X hX u w

/-- Expansion of the quadratic form on a 2-dim combination. -/
theorem q_expand (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (u w : Fin n → ℝ) (a b : ℝ) :
    q X (a • u + b • w)
      = a ^ 2 * q X u + 2 * (a * b) * bl X u w + b ^ 2 * q X w :=
  FloodBridges.q_expand X hX u w a b

/-- Self-dot expansion on a two-vector combination. -/
theorem dot_expand (u w : Fin n → ℝ) (a b : ℝ) :
    (a • u + b • w) ⬝ᵥ (a • u + b • w)
      = a ^ 2 * (u ⬝ᵥ u) + 2 * (a * b) * (u ⬝ᵥ w) + b ^ 2 * (w ⬝ᵥ w) :=
  FloodBridges.dot_expand u w a b

/-- Nonnegativity of the self dot product over ℝ. -/
theorem dot_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  FloodBridges.dot_self_nonneg v

/-- v ⬝ᵥ (G *ᵥ v) = |Dv|² + v ⬝ᵥ (D *ᵥ v) for G = D² + D, D symmetric. -/
theorem qG_split (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((D * D + D) *ᵥ v)
      = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (D *ᵥ v) :=
  FloodBridges.qG_split D hD v

/-- Cauchy–Schwarz for the dot product. -/
theorem cs_dot (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) :=
  FloodBridges.cs_dot u v

/-- The lift: a vector strictly above the Rayleigh-3 line for D sits strictly
above the Rayleigh-12 line for G = D² + D. Pure Cauchy–Schwarz. -/
theorem high_vector_G (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) (hs : 0 < v ⬝ᵥ v)
    (hv : 3 * (v ⬝ᵥ v) < v ⬝ᵥ (D *ᵥ v)) :
    12 * (v ⬝ᵥ v) < v ⬝ᵥ ((D * D + D) *ᵥ v) :=
  FloodBridges.high_vector_G D hD v hs hv

/-- THE UNCONDITIONAL ENTANGLEMENT THEOREM. -/
theorem entanglement_unconditional
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (u w : Fin n → ℝ)
    (hu : 3 * (u ⬝ᵥ u) < u ⬝ᵥ (D *ᵥ u)) :
    (u ⬝ᵥ (D *ᵥ u) - 3 * (u ⬝ᵥ u)) * (w ⬝ᵥ (D *ᵥ w) - 3 * (w ⬝ᵥ w))
      ≤ (u ⬝ᵥ (D *ᵥ w) - 3 * (u ⬝ᵥ w)) ^ 2 :=
  FloodBridges.entanglement_unconditional D hD ones hG u w hu

/-- The ⊥𝟙 bound follows from the quotient identity
D² + D = 6J + 12I − MᵀM. -/
theorem quotient_gives_G_bound
    (D M J : Matrix (Fin n) (Fin n) ℝ) (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M) :
    ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
      v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v) :=
  FloodBridges.quotient_gives_G_bound D M J ones hJ hquot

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
