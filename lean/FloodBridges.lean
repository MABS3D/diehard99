/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodBridges.lean — mathlib formalization of the SPECTRAL BRIDGES behind the
Flood Spectrum theorems (flood-spectrum.tex, rounds 1–4).

Together with FloodSpectrumCore.lean (mathlib-free integer core), this file
formalizes the analytic engine, in two layers:

LAYER 1 (SH-relative): eigen_transfer, commute_poly, psd_kernel, and
entanglement_pair — the last from the named hypothesis SH ("λ₂(D) ≤ 3 with
top eigenvector x₊"), by the constructive projection
v = ⟨x₊,w⟩·u − ⟨x₊,u⟩·w ⊥ x₊. No eigenvalue counting, no Sylvester.

LAYER 2 (Round 5, UNCONDITIONAL): SH is eliminated from the trust base.
`entanglement_from_quotient` derives the pair bound
  (q_D(u) − 3|u|²)(q_D(w) − 3|w|²) ≤ (bl_D(u,w) − 3⟨u,w⟩)²
from ONLY the quotient identity D² + D = 6J + 12I − MᵀM — the defining
combinatorial equation of the t = 6 flood quotient. Engine: Cauchy–Schwarz
lifts any vector above the Rayleigh-3 line of D above the Rayleigh-12 line
of G′ = D² + D (`high_vector_G`), while ⟂𝟙 vectors obey
v⬝ᵥG′v = 12|v|² − |Mv|² ≤ 12|v|² (`quotient_gives_G_bound`); a
positive-definite 2×2 entanglement failure would put a ⟂𝟙 vector above
the Rayleigh-12 line — contradiction. Instantiated at cycle indicators this
is e_ij² ≥ (ℓᵢ+2eᵢ)(ℓⱼ+2eⱼ), the Entanglement Lemma.

Not formalized (remaining, none load-bearing for the entanglement chain):
the exact forced-spectrum multiplicities (needs mathlib spectral theorem —
future project), the Bessel/trace bound r ≤ 8, and D ⪰ −4I from row sums.
-/

import Mathlib

open Matrix

namespace FloodBridges

variable {n : ℕ}

/-- Quadratic form of a matrix. -/
def q (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ (X *ᵥ v)

/-- Bilinear form of a matrix. -/
def bl (X : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) : ℝ := u ⬝ᵥ (X *ᵥ w)

/-! ### Lemma 1's engine: polynomial eigenvalue transfer and commutation -/

/-- If D v = θ v then (D² + D) v = (θ² + θ) v : the eigenvalue-transfer step
θ² + θ = g of the Flood Spectrum Theorem. -/
theorem eigen_transfer (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (θ : ℝ)
    (h : D *ᵥ v = θ • v) :
    (D * D + D) *ᵥ v = (θ ^ 2 + θ) • v := by
  have h2 : (D * D) *ᵥ v = (θ ^ 2) • v := by
    rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul, sq]
  rw [add_mulVec, h2, h, ← add_smul]

/-- D commutes with G′ = D² + D. -/
theorem commute_poly (D : Matrix (Fin n) (Fin n) ℝ) :
    (D * D + D) * D = D * (D * D + D) := by
  noncomm_ring

/-! ### The Entanglement engine -/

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

/-! ### Lemma 7's engine: PSD kernel forcing -/

/-- Real symmetric form of positive semidefiniteness. -/
theorem posSemidef_isSymm (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    A.IsSymm := by
  ext i j
  have h2 := congrFun (congrFun hA.1 i) j
  simpa [Matrix.conjTranspose_apply] using h2

/-- For a positive semidefinite matrix, a vector where the quadratic form
vanishes lies in the kernel: the engine behind (D + 4I) z_C = 0, hence
M z_C = 0 and A z_C = 0 for chordless even cycles. Classical perturbation
proof: 0 ≤ q(v + t·y) = 2t·bl(y,v) + t²·q(y) for all t forces bl(y,v) = 0
for every y; take y = A v. -/
theorem psd_kernel (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (v : Fin n → ℝ) (hv : v ⬝ᵥ (A *ᵥ v) = 0) :
    A *ᵥ v = 0 := by
  have hs : A.IsSymm := posSemidef_isSymm A hA
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x; simpa using hA.dotProduct_mulVec_nonneg x
  have key : ∀ y : Fin n → ℝ, y ⬝ᵥ (A *ᵥ v) = 0 := by
    intro y
    by_contra hc
    set c := y ⬝ᵥ (A *ᵥ v) with hcdef
    set B := y ⬝ᵥ (A *ᵥ y) with hBdef
    have hB0 : 0 ≤ B := hpsd y
    have hBpos : 0 < B + 1 := by linarith
    set t : ℝ := -c / (B + 1) with htdef
    have hq : 0 ≤ q A ((1:ℝ) • v + t • y) := by
      have := hpsd ((1:ℝ) • v + t • y)
      simpa [q] using this
    rw [q_expand A hs v y 1 t] at hq
    have hqv0 : q A v = 0 := hv
    have hblc : bl A v y = c := by
      rw [bl_comm A hs v y]; rfl
    rw [hqv0, hblc] at hq
    -- 0 ≤ 2·t·c + t²·B with t = −c/(B+1) contradicts c ≠ 0
    have hcne : c ≠ 0 := hc
    have hc2 : 0 < c ^ 2 := by positivity
    have ht : t = -c / (B + 1) := htdef
    rw [ht] at hq
    have hq' : 0 ≤ 1 ^ 2 * 0 + 2 * (1 * (-c / (B + 1))) * c
        + (-c / (B + 1)) ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := hq
    have hBB : y ⬝ᵥ (A *ᵥ y) = B := rfl
    rw [hBB] at hq'
    have hcl : 0 ≤ (-(2 * c ^ 2)) * (B + 1) + c ^ 2 * B := by
      have h1 : (0:ℝ) < (B + 1) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hq' (le_of_lt h1)
      field_simp at this ⊢
      nlinarith [this]
    nlinarith [hcl, hc2, hB0]
  have hAv := key (A *ᵥ v)
  exact dotProduct_self_eq_zero.mp hAv

/-- THE ENTANGLEMENT ENGINE. Let X be symmetric with quadratic form ≤ 0 on
the orthogonal complement of x₊ (the "λ₂ ≤ 0 after shift" half of SH). Then
for every u with q(u) > 0 and every w:
    bl(u,w)² ≥ q(u) · q(w).
Applied to X = D − 3I and the indicator vectors of two cycles this is
e_ij² ≥ (ℓᵢ+2eᵢ)(ℓⱼ+2eⱼ); applied to unions and arcs it is Lemmas 8 and 9. -/
theorem entanglement_pair (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm)
    (xp : Fin n → ℝ)
    (SH : ∀ v : Fin n → ℝ, xp ⬝ᵥ v = 0 → q X v ≤ 0)
    (u w : Fin n → ℝ) (hu : 0 < q X u) :
    q X u * q X w ≤ (bl X u w) ^ 2 := by
  set a : ℝ := xp ⬝ᵥ w with ha
  set b : ℝ := -(xp ⬝ᵥ u) with hb
  -- b ≠ 0: otherwise u ⊥ x₊ and SH contradicts q(u) > 0
  have hbne : b ≠ 0 := by
    intro h0
    have hup : xp ⬝ᵥ u = 0 := by
      have : -(xp ⬝ᵥ u) = 0 := by rw [← hb, h0]
      linarith
    have := SH u hup
    linarith
  -- v := a•u + b•w is orthogonal to x₊
  have hv : xp ⬝ᵥ (a • u + b • w) = 0 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [ha, hb]; ring
  have hqv : q X (a • u + b • w) ≤ 0 := SH _ hv
  rw [q_expand X hX u w a b] at hqv
  -- manual algebraic finish:
  --   q(u)·(expansion) = (a·q(u) + b·bl)² + b²·(q(u)·q(w) − bl²)
  have key : q X u * (a ^ 2 * q X u + 2 * (a * b) * bl X u w + b ^ 2 * q X w)
      = (a * q X u + b * bl X u w) ^ 2
        + b ^ 2 * (q X u * q X w - (bl X u w) ^ 2) := by ring
  have h1 : q X u * (a ^ 2 * q X u + 2 * (a * b) * bl X u w + b ^ 2 * q X w)
      ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) hqv
  have h2 : (a * q X u + b * bl X u w) ^ 2
      + b ^ 2 * (q X u * q X w - (bl X u w) ^ 2) ≤ 0 := key ▸ h1
  have hb2 : 0 < b ^ 2 := by positivity
  nlinarith [sq_nonneg (a * q X u + b * bl X u w)]

/-- Integer-form corollary in the shape used by the paper: if q(u) and q(w)
are the integer masses p₁ > 0, p₂ and bl(u,w) is the integer edge count e,
then e² ≥ p₁ p₂. (Same statement; recorded for the paper-to-Lean map.) -/
theorem entanglement_integer_form (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsSymm) (xp : Fin n → ℝ)
    (SH : ∀ v : Fin n → ℝ, xp ⬝ᵥ v = 0 → q X v ≤ 0)
    (u w : Fin n → ℝ) (p₁ p₂ e : ℤ)
    (hp₁ : (p₁ : ℝ) = q X u) (hp₂ : (p₂ : ℝ) = q X w)
    (he : (e : ℝ) = bl X u w) (hpos : 0 < p₁) :
    p₁ * p₂ ≤ e ^ 2 := by
  have hup : 0 < q X u := by rw [← hp₁]; exact_mod_cast hpos
  have := entanglement_pair X hX xp SH u w hup
  have : (p₁ : ℝ) * p₂ ≤ (e : ℝ) ^ 2 := by rw [hp₁, hp₂, he]; exact this
  exact_mod_cast this

/-! ### Round 5: entanglement UNCONDITIONAL from the quotient identity.
No spectral theorem, no SH hypothesis: Cauchy–Schwarz + the constructive
⊥𝟙 projection. The trust base shrinks to the combinatorial matrix identity
D² + D = 6J + 12I − MᵀM itself — the defining equation of the quotient. -/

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

/-- THE UNCONDITIONAL ENTANGLEMENT THEOREM. Assume only the ⊥𝟙 bound on
G = D² + D (supplied by the quotient identity). Then for every u strictly
above the Rayleigh-3 line and every w, the pair bound holds:
  (q_D(u) − 3|u|²)(q_D(w) − 3|w|²) ≤ (bl_D(u,w) − 3⟨u,w⟩)².
Instantiated at cycle indicators: e_ij² ≥ (ℓᵢ + 2eᵢ)(ℓⱼ + 2eⱼ). -/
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
D² + D = 6J + 12I − MᵀM (J given through its action J v = ⟨𝟙,v⟩ 𝟙). -/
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
             dotProduct_zero, mul_zero, zero_add]
  have : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) ≥ 0 := hMv ▸ hMnn
  linarith

/-- COMPOSED: the quotient identity alone implies the entanglement pair
bound — the full formal bridge with the combinatorial identity as the only
mathematical input. -/
theorem entanglement_from_quotient
    (D M J : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm) (ones : Fin n → ℝ)
    (hJ : ∀ v : Fin n → ℝ, J *ᵥ v = (ones ⬝ᵥ v) • ones)
    (hquot : D * D + D
      = (6 : ℝ) • J + (12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * M)
    (u w : Fin n → ℝ)
    (hu : 3 * (u ⬝ᵥ u) < u ⬝ᵥ (D *ᵥ u)) :
    (u ⬝ᵥ (D *ᵥ u) - 3 * (u ⬝ᵥ u)) * (w ⬝ᵥ (D *ᵥ w) - 3 * (w ⬝ᵥ w))
      ≤ (u ⬝ᵥ (D *ᵥ w) - 3 * (u ⬝ᵥ w)) ^ 2 :=
  entanglement_unconditional D hD ones
    (quotient_gives_G_bound D M J ones hJ hquot) u w hu

/-! ### Round 6: the −4 side, elementary. D ⪰ −4I on 𝟙^⊥, kernel forcing,
and the full Lemma 7 (Mz = 0) from combinatorial identities only. -/

/-- Unified band lift: OUTSIDE the Rayleigh band [−4, 3] of D, the G′-form
exceeds 12. Both escape directions give (p+4s)(p−3s) > 0. -/
theorem outside_band_G (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) (hs : 0 < v ⬝ᵥ v)
    (hv : 3 * (v ⬝ᵥ v) < v ⬝ᵥ (D *ᵥ v) ∨ v ⬝ᵥ (D *ᵥ v) < -4 * (v ⬝ᵥ v)) :
    12 * (v ⬝ᵥ v) < v ⬝ᵥ ((D * D + D) *ᵥ v) := by
  rw [qG_split D hD v]
  have hcs := cs_dot v (D *ᵥ v)
  rcases hv with h | h
  · nlinarith [hcs, hs, sq_nonneg (v ⬝ᵥ (D *ᵥ v) - 3 * (v ⬝ᵥ v)),
               sq_nonneg (v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v))]
  · nlinarith [hcs, hs, sq_nonneg (v ⬝ᵥ (D *ᵥ v) - 3 * (v ⬝ᵥ v)),
               sq_nonneg (v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v))]

/-- D ⪰ −4I on 𝟙^⊥, from the quotient bound alone. -/
theorem neg4_bound_perp (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (v : Fin n → ℝ) (hv1 : ones ⬝ᵥ v = 0) :
    -4 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
  rcases eq_or_lt_of_le (dot_self_nonneg v) with h0 | hs
  · have hv0 : v = 0 := dotProduct_self_eq_zero.mp h0.symm
    subst hv0; simp
  · by_contra hcon
    rw [not_le] at hcon
    exact absurd (hG v hv1)
      (not_le.mpr (outside_band_G D hD v hs (Or.inr hcon)))

/-- Kernel forcing restricted to 𝟙^⊥: the (D+4I)-form is nonnegative there
and vanishes at z ⊥ 𝟙 ⟹ (D+4I)z is orthogonal to every y ⊥ 𝟙. -/
theorem psd_kernel_perp (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (ones : Fin n → ℝ)
    (hpsd : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
            0 ≤ v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v))
    (z : Fin n → ℝ) (hz1 : ones ⬝ᵥ z = 0)
    (hz0 : z ⬝ᵥ (D *ᵥ z) + 4 * (z ⬝ᵥ z) = 0) :
    ∀ y : Fin n → ℝ, ones ⬝ᵥ y = 0 →
      y ⬝ᵥ (D *ᵥ z) + 4 * (y ⬝ᵥ z) = 0 := by
  intro y hy1
  by_contra hc
  set c := y ⬝ᵥ (D *ᵥ z) + 4 * (y ⬝ᵥ z) with hcdef
  set B := y ⬝ᵥ (D *ᵥ y) + 4 * (y ⬝ᵥ y) with hBdef
  have hB0 : 0 ≤ B := hpsd y hy1
  have hBpos : (0:ℝ) < B + 1 := by linarith
  set t : ℝ := -c / (B + 1) with htdef
  have hperp : ones ⬝ᵥ ((1:ℝ) • z + t • y) = 0 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hz1, hy1]; simp
  have hq := hpsd _ hperp
  have hqe : ((1:ℝ) • z + t • y) ⬝ᵥ (D *ᵥ ((1:ℝ) • z + t • y))
      + 4 * (((1:ℝ) • z + t • y) ⬝ᵥ ((1:ℝ) • z + t • y))
      = (z ⬝ᵥ (D *ᵥ z) + 4 * (z ⬝ᵥ z)) + 2 * t * c + t ^ 2 * B := by
    have h1 := q_expand D hD z y 1 t
    have h2 := dot_expand z y 1 t
    unfold q bl at h1
    have hsym : z ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ z) := by
      have h3 := bl_comm D hD z y; unfold bl at h3; exact h3
    have hsymd : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm z y
    rw [h1, h2, hcdef, hBdef]
    rw [hsym, hsymd]; ring
  rw [hqe, hz0, zero_add] at hq
  have hc2 : 0 < c ^ 2 := by positivity
  rw [htdef] at hq
  have hcl : 0 ≤ (-(2 * c ^ 2)) * (B + 1) + c ^ 2 * B := by
    have h1 : (0:ℝ) < (B + 1) ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hq (le_of_lt h1)
    field_simp at h2 ⊢
    nlinarith [h2]
  nlinarith [hcl, hc2, hB0]

/-- THE ELEMENTARY LEMMA 7. With the combinatorial row identities
(M𝟙 = 12·𝟙₆, D𝟙 = 14𝟙 − m, m = Mᵀ𝟙₆, and block-(1,2): MD = 6J − 3M as an
action), a z ⊥ 𝟙 at the −4 boundary is forced into the kernel EXACTLY:
(D + 4I) z = 0 and M z = 0. The γ-computation: (D+4I)z = γ𝟙 and
27γ = −72γ, so γ = 0. -/
theorem alternation_forcing {k : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (M : Matrix (Fin k) (Fin n) ℝ)
    (ones : Fin n → ℝ) (ones6 : Fin k → ℝ) (mvec : Fin n → ℝ)
    (h27 : ones ⬝ᵥ ones = 27) (h6 : ones6 ⬝ᵥ ones6 = 6)
    (hM1 : M *ᵥ ones = (12:ℝ) • ones6)
    (hmdef : mvec = Mᵀ *ᵥ ones6)
    (hD1 : D *ᵥ ones = (14:ℝ) • ones - mvec)
    (hMD : ∀ v : Fin n → ℝ, M *ᵥ (D *ᵥ v)
      = (6 * (ones ⬝ᵥ v)) • ones6 - (3:ℝ) • (M *ᵥ v))
    (z : Fin n → ℝ) (hz1 : ones ⬝ᵥ z = 0)
    (hker : ∀ y : Fin n → ℝ, ones ⬝ᵥ y = 0 →
            y ⬝ᵥ (D *ᵥ z) + 4 * (y ⬝ᵥ z) = 0) :
    D *ᵥ z + (4:ℝ) • z = 0 ∧ M *ᵥ z = 0 := by
  set X := D *ᵥ z + (4:ℝ) • z with hX
  have hyX : ∀ y : Fin n → ℝ, y ⬝ᵥ X = y ⬝ᵥ (D *ᵥ z) + 4 * (y ⬝ᵥ z) := by
    intro y
    rw [hX, dotProduct_add, dotProduct_smul]
    simp [smul_eq_mul]
  set γ := ones ⬝ᵥ X with hγ
  -- Step 1: X = (γ/27) • ones
  have hXform : X = (γ / 27) • ones := by
    set w := X - (γ / 27) • ones with hw
    have hw1 : ones ⬝ᵥ w = 0 := by
      rw [hw, dotProduct_sub, dotProduct_smul, h27, ← hγ]
      simp only [smul_eq_mul]
      ring
    have hwX : w ⬝ᵥ X = 0 := by
      rw [hyX w]
      exact hker w hw1
    have hwones : w ⬝ᵥ ones = 0 := by
      rw [dotProduct_comm]; exact hw1
    have hww : w ⬝ᵥ w = 0 := by
      nth_rewrite 2 [hw]
      rw [dotProduct_sub, hwX, dotProduct_smul, hwones]
      simp
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
    have hX0 : X - (γ / 27) • ones = 0 := by rw [← hw]; exact hw0
    have := sub_eq_zero.mp hX0
    exact this
  -- Step 2: M z = (12 * (γ/27)) • ones6
  have hMX : M *ᵥ X = M *ᵥ z := by
    rw [hX, mulVec_add, mulVec_smul, hMD z, hz1]
    simp only [mul_zero, zero_smul, zero_sub]
    module
  have hMz : M *ᵥ z = (12 * (γ / 27)) • ones6 := by
    rw [← hMX, hXform, mulVec_smul, hM1, smul_smul]
    congr 1
    ring
  -- Step 3: 27γ = −72γ hence γ = 0
  have hγ0 : γ = 0 := by
    have h1 : γ = ones ⬝ᵥ (D *ᵥ z) + 4 * (ones ⬝ᵥ z) := by
      rw [hγ, hyX ones]
    rw [hz1, mul_zero, add_zero] at h1
    have h2 : ones ⬝ᵥ (D *ᵥ z) = z ⬝ᵥ (D *ᵥ ones) := by
      have h3 := bl_comm D hD ones z; unfold bl at h3; exact h3
    rw [h2, hD1, dotProduct_sub, dotProduct_smul] at h1
    have h4 : z ⬝ᵥ ones = 0 := by rw [dotProduct_comm]; exact hz1
    rw [h4] at h1
    have h5 : z ⬝ᵥ mvec = 72 * (γ / 27) := by
      rw [hmdef, dotProduct_mulVec, vecMul_transpose, hMz,
          smul_dotProduct, h6]
      simp only [smul_eq_mul]
      ring
    rw [h5] at h1
    simp only [smul_eq_mul, mul_zero, zero_sub] at h1
    -- h1 : γ = −(72 * (γ/27)):  27γ = −72γ  ⟹  γ = 0
    have : γ * 27 = -(72 * γ) := by
      field_simp at h1
      linarith [h1]
    linarith [this]
  refine ⟨?_, ?_⟩
  · rw [hXform, hγ0]; simp
  · rw [hMz, hγ0]; simp

/-- COMPOSED LEMMA 7, quotient-to-kernel: from the quotient bound and the
combinatorial row identities alone, a z ⊥ 𝟙 at the −4 boundary satisfies
(D + 4I) z = 0 and M z = 0. The complete trust base: the defining equations
of the t = 6 flood quotient. -/
theorem lemma7_from_quotient {k : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (M : Matrix (Fin k) (Fin n) ℝ)
    (ones : Fin n → ℝ) (ones6 : Fin k → ℝ) (mvec : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (h27 : ones ⬝ᵥ ones = 27) (h6 : ones6 ⬝ᵥ ones6 = 6)
    (hM1 : M *ᵥ ones = (12:ℝ) • ones6)
    (hmdef : mvec = Mᵀ *ᵥ ones6)
    (hD1 : D *ᵥ ones = (14:ℝ) • ones - mvec)
    (hMD : ∀ v : Fin n → ℝ, M *ᵥ (D *ᵥ v)
      = (6 * (ones ⬝ᵥ v)) • ones6 - (3:ℝ) • (M *ᵥ v))
    (z : Fin n → ℝ) (hz1 : ones ⬝ᵥ z = 0)
    (hz0 : z ⬝ᵥ (D *ᵥ z) + 4 * (z ⬝ᵥ z) = 0) :
    D *ᵥ z + (4:ℝ) • z = 0 ∧ M *ᵥ z = 0 := by
  have hpsd : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
      0 ≤ v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v) := by
    intro v hv
    have := neg4_bound_perp D hD ones hG v hv
    linarith
  exact alternation_forcing D hD M ones ones6 mvec h27 h6 hM1 hmdef hD1 hMD z
    hz1 (psd_kernel_perp D hD ones hpsd z hz1 hz0)

end FloodBridges
