/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodSpectralCount.lean — the spectral multiplicity count for the flood
quotient: D has AT MOST ONE eigenvalue OUTSIDE the band [−4, 3], counting
multiplicity. In particular at most one eigenvalue > 3 (the task's headline),
at most one < −4, and no high/low pair.

Core argument (self-contained, dot-product only): if b_i, b_j are orthonormal
eigenvectors of D with eigenvalues μ, ν whose transferred values
g = μ² + μ, ν² + ν both exceed 12, then either b_i itself is ⊥ 𝟙 (and
q_{G′}(b_i) = g_i > 12 = 12|b_i|² contradicts the quotient bound), or the
combination w = (𝟙⬝b_j) • b_i − (𝟙⬝b_i) • b_j is ⊥ 𝟙 with
q_{G′}(w) = a²g_i + c²g_j > 12(a² + c²) = 12|w|² — contradiction again.
Both escape directions μ > 3 and μ < −4 give μ² + μ > 12, via
(μ−3)(μ+4) > 0 resp. (3−μ)(−4−μ) > 0.

API layer: instantiated at the mathlib spectral theorem
(Matrix.IsHermitian.eigenvectorBasis, Mathlib/Analysis/Matrix/Spectrum.lean),
with the inner-product-to-dotProduct bridge for EuclideanSpace ℝ (Fin n)
(EuclideanSpace.inner_eq_star_dotProduct + star_trivial + dotProduct_comm).

`eigen_transfer` is copied verbatim from FloodBridges.lean so this file is
self-contained (import Mathlib only). Zero sorry, zero new axioms.
-/

import Mathlib

open Matrix

namespace FloodSpectralCount

variable {n : ℕ}

/-! ### Copied verbatim from FloodBridges -/

/-- If D v = θ v then (D² + D) v = (θ² + θ) v : the eigenvalue-transfer step
θ² + θ = g of the Flood Spectrum Theorem. (Copied from FloodBridges.) -/
theorem eigen_transfer (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (θ : ℝ)
    (h : D *ᵥ v = θ • v) :
    (D * D + D) *ᵥ v = (θ ^ 2 + θ) • v := by
  have h2 : (D * D) *ᵥ v = (θ ^ 2) • v := by
    rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul, sq]
  rw [add_mulVec, h2, h, ← add_smul]

/-! ### The scalar fact: outside the band [−4, 3], the G′-eigenvalue exceeds 12 -/

/-- μ > 3 or μ < −4 forces μ² + μ > 12: both factors of (μ−3)(μ+4) flip sign
together outside the band. -/
theorem outside_band_g12 {μ : ℝ} (h : 3 < μ ∨ μ < -4) : 12 < μ ^ 2 + μ := by
  rcases h with h | h
  · nlinarith [mul_pos (show (0:ℝ) < μ - 3 by linarith)
      (show (0:ℝ) < μ + 4 by linarith)]
  · nlinarith [mul_pos (show (0:ℝ) < 3 - μ by linarith)
      (show (0:ℝ) < -4 - μ by linarith)]

/-! ### Computations on the ⊥𝟙 witness w = (𝟙⬝b_j) • b_i − (𝟙⬝b_i) • b_j -/

/-- The standard 2-eigenvector combination is orthogonal to 𝟙 (bilinearity,
cross cancellation). -/
theorem combo_perp (ones bi bj : Fin n → ℝ) :
    ones ⬝ᵥ ((ones ⬝ᵥ bj) • bi - (ones ⬝ᵥ bi) • bj) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- |a•b_i − c•b_j|² = a² + c² for orthonormal b_i, b_j. -/
theorem combo_norm (bi bj : Fin n → ℝ) (a c : ℝ)
    (hii : bi ⬝ᵥ bi = 1) (hjj : bj ⬝ᵥ bj = 1) (hij : bi ⬝ᵥ bj = 0) :
    (a • bi - c • bj) ⬝ᵥ (a • bi - c • bj) = a ^ 2 + c ^ 2 := by
  have hji : bj ⬝ᵥ bi = 0 := by rw [dotProduct_comm]; exact hij
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hii, hjj, hij, hji]
  ring

/-- q_{G′}(a•b_i − c•b_j) = a²g_i + c²g_j for orthonormal G′-eigenvectors
(cross terms vanish by orthogonality). -/
theorem combo_qG (D : Matrix (Fin n) (Fin n) ℝ) (bi bj : Fin n → ℝ)
    (gi gj a c : ℝ)
    (hGbi : (D * D + D) *ᵥ bi = gi • bi)
    (hGbj : (D * D + D) *ᵥ bj = gj • bj)
    (hii : bi ⬝ᵥ bi = 1) (hjj : bj ⬝ᵥ bj = 1) (hij : bi ⬝ᵥ bj = 0) :
    (a • bi - c • bj) ⬝ᵥ ((D * D + D) *ᵥ (a • bi - c • bj))
      = a ^ 2 * gi + c ^ 2 * gj := by
  have hji : bj ⬝ᵥ bi = 0 := by rw [dotProduct_comm]; exact hij
  rw [mulVec_sub, mulVec_smul, mulVec_smul, hGbi, hGbj]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hii, hjj, hij, hji]
  ring

/-! ### The core count theorem (dot-product form, no spectral API) -/

/-- CORE: two orthonormal eigenvectors of D whose transferred eigenvalues
μ² + μ and ν² + ν both exceed 12 contradict the quotient bound
q_{G′} ≤ 12 on 𝟙^⊥. Case split: if b_i ⊥ 𝟙 use b_i directly; otherwise the
combination w = (𝟙⬝b_j) • b_i − (𝟙⬝b_i) • b_j is ⊥ 𝟙, nonzero
(c = 𝟙⬝b_i ≠ 0), and strictly above the Rayleigh-12 line of G′. -/
theorem two_high_core (D : Matrix (Fin n) (Fin n) ℝ) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (bi bj : Fin n → ℝ) (μ ν : ℝ)
    (hbi : D *ᵥ bi = μ • bi) (hbj : D *ᵥ bj = ν • bj)
    (hii : bi ⬝ᵥ bi = 1) (hjj : bj ⬝ᵥ bj = 1) (hij : bi ⬝ᵥ bj = 0)
    (hgi : 12 < μ ^ 2 + μ) (hgj : 12 < ν ^ 2 + ν) : False := by
  have hGbi : (D * D + D) *ᵥ bi = (μ ^ 2 + μ) • bi := eigen_transfer D bi μ hbi
  have hGbj : (D * D + D) *ᵥ bj = (ν ^ 2 + ν) • bj := eigen_transfer D bj ν hbj
  by_cases hcz : ones ⬝ᵥ bi = 0
  · -- b_i itself is ⊥ 𝟙 with q_{G′}(b_i) = μ² + μ > 12 = 12|b_i|²
    have hq := hG bi hcz
    rw [hGbi] at hq
    simp only [dotProduct_smul, smul_eq_mul, hii, mul_one] at hq
    linarith
  · -- the ⊥𝟙 witness in span(b_i, b_j)
    have hq := hG _ (combo_perp ones bi bj)
    rw [combo_qG D bi bj (μ ^ 2 + μ) (ν ^ 2 + ν) _ _ hGbi hGbj hii hjj hij,
        combo_norm bi bj _ _ hii hjj hij] at hq
    have hc2 : 0 < (ones ⬝ᵥ bi) ^ 2 :=
      (sq_nonneg _).lt_of_ne (Ne.symm (pow_ne_zero 2 hcz))
    nlinarith [hq, hc2,
      mul_nonneg (sq_nonneg (ones ⬝ᵥ bj)) (le_of_lt (sub_pos.mpr hgi)),
      mul_pos hc2 (sub_pos.mpr hgj)]

/-- Band form of the core: eigenvalues both outside [−4, 3] are impossible
for orthonormal eigenvectors, given the quotient bound. -/
theorem two_outside_core (D : Matrix (Fin n) (Fin n) ℝ) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (bi bj : Fin n → ℝ) (μ ν : ℝ)
    (hbi : D *ᵥ bi = μ • bi) (hbj : D *ᵥ bj = ν • bj)
    (hii : bi ⬝ᵥ bi = 1) (hjj : bj ⬝ᵥ bj = 1) (hij : bi ⬝ᵥ bj = 0)
    (hμ : 3 < μ ∨ μ < -4) (hν : 3 < ν ∨ ν < -4) : False :=
  two_high_core D ones hG bi bj μ ν hbi hbj hii hjj hij
    (outside_band_g12 hμ) (outside_band_g12 hν)

/-! ### The spectral API bridge: eigenvectorBasis orthonormality in
dotProduct form -/

/-- Orthonormality of the Hermitian eigenbasis, translated from the
EuclideanSpace inner product to the raw dot product of the underlying
functions. The bridge: ⟪x, y⟫_ℝ = ofLp y ⬝ᵥ star (ofLp x) (definitional),
star is trivial over ℝ, and ⬝ᵥ is commutative. -/
theorem basis_dot {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsHermitian)
    (i j : Fin n) :
    WithLp.ofLp (hD.eigenvectorBasis i) ⬝ᵥ WithLp.ofLp (hD.eigenvectorBasis j)
      = if i = j then (1 : ℝ) else 0 := by
  have hON := orthonormal_iff_ite.mp hD.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hON
  rw [star_trivial, dotProduct_comm] at hON
  exact hON

/-! ### THE MULTIPLICITY COUNT -/

/-- MASTER COUNT THEOREM: under the quotient bound q_{G′} ≤ 12 on 𝟙^⊥,
no two distinct eigenbasis indices can both carry eigenvalues outside the
band [−4, 3]. Counting multiplicity, at most ONE eigenvalue of D escapes
the band. -/
theorem at_most_one_outside_band (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (i j : Fin n) (hne : i ≠ j)
    (hi : 3 < hD.eigenvalues i ∨ hD.eigenvalues i < -4)
    (hj : 3 < hD.eigenvalues j ∨ hD.eigenvalues j < -4) : False := by
  refine two_outside_core D ones hG _ _ _ _ (hD.mulVec_eigenvectorBasis i)
    (hD.mulVec_eigenvectorBasis j) ?_ ?_ ?_ hi hj
  · have h := basis_dot hD i i
    rwa [if_pos rfl] at h
  · have h := basis_dot hD j j
    rwa [if_pos rfl] at h
  · have h := basis_dot hD i j
    rwa [if_neg hne] at h

/-- THE HEADLINE: D has at most one eigenvalue exceeding 3, counting
multiplicity — two distinct eigenbasis indices cannot both carry
eigenvalues > 3. -/
theorem at_most_one_high (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (i j : Fin n) (hne : i ≠ j)
    (hi : 3 < hD.eigenvalues i) (hj : 3 < hD.eigenvalues j) : False :=
  at_most_one_outside_band D hD ones hG i j hne (Or.inl hi) (Or.inl hj)

/-- THE TWIN: an eigenvalue > 3 and an eigenvalue < −4 cannot coexist at
distinct eigenbasis indices. -/
theorem at_most_one_high_low (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (i j : Fin n) (hne : i ≠ j)
    (hi : 3 < hD.eigenvalues i) (hj : hD.eigenvalues j < -4) : False :=
  at_most_one_outside_band D hD ones hG i j hne (Or.inl hi) (Or.inr hj)

/-- Bonus twin: two eigenvalues < −4 at distinct indices are equally
impossible (μ < −4 also gives μ² + μ > 12). -/
theorem at_most_one_low (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (i j : Fin n) (hne : i ≠ j)
    (hi : hD.eigenvalues i < -4) (hj : hD.eigenvalues j < -4) : False :=
  at_most_one_outside_band D hD ones hG i j hne (Or.inr hi) (Or.inr hj)

/-- The count, stated as a cardinality: any finite set of eigenbasis indices
whose eigenvalues all exceed 3 has at most one element. -/
theorem card_high_le_one (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, 3 < hD.eigenvalues i) :
    s.card ≤ 1 := by
  by_contra hcard
  rw [not_le] at hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact at_most_one_high D hD ones hG a b hab (hs a ha) (hs b hb)

/-- The cardinality count for the full band: at most one index carries an
eigenvalue outside [−4, 3]. -/
theorem card_outside_band_le_one (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (s : Finset (Fin n))
    (hs : ∀ i ∈ s, 3 < hD.eigenvalues i ∨ hD.eigenvalues i < -4) :
    s.card ≤ 1 := by
  by_contra hcard
  rw [not_le] at hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact at_most_one_outside_band D hD ones hG a b hab (hs a ha) (hs b hb)

/-- Real-symmetric entry point: over ℝ, IsSymm and IsHermitian coincide;
restated so the flood files (which carry D.IsSymm) can use the count
directly. -/
theorem at_most_one_high_of_isSymm (D : Matrix (Fin n) (Fin n) ℝ)
    (hDs : D.IsSymm) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (i j : Fin n) (hne : i ≠ j)
    (hi : 3 < (Matrix.isHermitian_iff_isSymm.mpr hDs).eigenvalues i)
    (hj : 3 < (Matrix.isHermitian_iff_isSymm.mpr hDs).eigenvalues j) :
    False :=
  at_most_one_high D (Matrix.isHermitian_iff_isSymm.mpr hDs) ones hG
    i j hne hi hj

end FloodSpectralCount
