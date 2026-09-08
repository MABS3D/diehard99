/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodHarmonic.lean — the HARMONIC LAW of Round 9 (flood-spectrum.tex,
Theorem harm): kernel verification of the CHORDLESS BAN, plus the global
parity law.

MAIN THEOREM (chordless_ban): under the quotient bound on 𝟙^⊥ (supplied
by the quotient identity via FloodBridges.quotient_gives_G_bound), a
chordless cycle of the 2-regular cover has length ≤ 8.  Engine: the
sampled cosine wave on the cycle is ⊥𝟙 with quadratic form exactly
4cos(2π/ℓ)·|wave|² (all trigonometry proved exactly via geometric sums
of exp((·)·I) — no numerics), the Cauchy–Schwarz lift caps ⊥𝟙 Rayleigh
quotients of D at 3, and 4cos(2π/ℓ) > 3 for ℓ ≥ 9 by the triple-angle
cubic.

ALSO (global_parity): off the diagonal, A² + A ≡ MᵀM (mod 2) over ℤ —
for every skeleton — from the quotient identity after substituting
D = A + 2B.

No sorry, no native_decide, standard axioms only.
-/

import Mathlib

open Matrix Finset

namespace FloodHarmonic

/-! ### Exact trigonometric sums via geometric series -/

theorem geom_vanish (l : ℕ) (c η : ℂ) (hne : η ≠ 1) (hpow : η ^ l = 1) :
    ∑ i ∈ Finset.range l, c * η ^ i = 0 := by
  rw [← Finset.mul_sum, geom_sum_eq hne l, hpow]
  simp

theorem exp_ne_one_of_frac (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Complex.exp (((r * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro hc
  rw [Complex.exp_eq_one_iff] at hc
  obtain ⟨m, hm⟩ := hc
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2 : ((r * (2 * Real.pi) : ℝ) : ℂ)
      = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    have hmul : ((r * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
        = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hm]
      push_cast
      ring
    exact mul_right_cancel₀ hI hmul
  have hre : r * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
    exact_mod_cast h2
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrm : r = (m : ℝ) := mul_right_cancel₀ hπ.ne' hre
  by_cases hm0 : m ≤ 0
  · have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    rw [hrm] at h0
    linarith
  · rw [not_le] at hm0
    have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    rw [hrm] at h1
    linarith

theorem exp_frac_pow (l a : ℕ) (hl : 0 < l) :
    Complex.exp (((((a : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ^ l
      = 1 := by
  rw [← Complex.exp_nat_mul]
  have hln : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h : (l : ℂ) * ((((((a : ℝ)) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      = (a : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    first
      | (field_simp; ring)
      | field_simp
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem re_exp_frac (l a c v : ℕ) (hl : 0 < l) :
    (Complex.exp (((((c : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      * Complex.exp (((((a : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ)
          * Complex.I) ^ v).re
      = Real.cos (((a * v + c : ℕ) : ℝ) * (2 * Real.pi / l)) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have hln : (l : ℝ) ≠ 0 := by
    exact_mod_cast hl.ne'
  have harg : ((((c : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
      + (v : ℂ) * ((((((a : ℝ)) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      = ((((a * v + c : ℕ) : ℝ) * (2 * Real.pi / l) : ℝ) : ℂ) * Complex.I := by
    push_cast
    first
      | (field_simp; ring)
      | field_simp
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- ∑_{v<l} cos((a·v+c)·(2π/l)) = 0 for 0 < a < l. -/
theorem sum_cos_arith (l a c : ℕ) (hl : 0 < l) (ha0 : 0 < a) (hal : a < l) :
    ∑ v ∈ Finset.range l,
        Real.cos (((a * v + c : ℕ) : ℝ) * (2 * Real.pi / l)) = 0 := by
  set ζc : ℂ :=
    Complex.exp (((((c : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    with hζc
  set ζa : ℂ :=
    Complex.exp (((((a : ℝ) / l) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    with hζa
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hne : ζa ≠ 1 := by
    rw [hζa]
    apply exp_ne_one_of_frac
    · have har : (0 : ℝ) < a := by exact_mod_cast ha0
      positivity
    · rw [div_lt_one hlr]
      exact_mod_cast hal
  have hpow : ζa ^ l = 1 := exp_frac_pow l a hl
  calc ∑ v ∈ Finset.range l,
        Real.cos (((a * v + c : ℕ) : ℝ) * (2 * Real.pi / l))
      = ∑ v ∈ Finset.range l, (ζc * ζa ^ v).re := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [hζc, hζa, re_exp_frac l a c v hl]
    _ = (∑ v ∈ Finset.range l, ζc * ζa ^ v).re := by
        rw [Complex.re_sum]
    _ = 0 := by rw [geom_vanish l ζc ζa hne hpow]; simp

theorem cos_mul_cos' (x y : ℝ) :
    Real.cos x * Real.cos y
      = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-! ### The numeric gate, by exact algebra -/

theorem cos_two_pi_div_nine_gt : Real.cos (2 * Real.pi / 9) > 3 / 4 := by
  set c := Real.cos (2 * Real.pi / 9) with hc
  have htriple : 4 * c ^ 3 - 3 * c = -(1 / 2) := by
    have h3 : (3 : ℝ) * (2 * Real.pi / 9) = 2 * Real.pi / 3 := by ring
    have ht := Real.cos_three_mul (2 * Real.pi / 9)
    rw [h3] at ht
    have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have harg : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [h23] at ht
    linarith
  have hlow : (1 : ℝ) / 2 < c := by
    have h2 : Real.cos (Real.pi / 3) < c := by
      rw [hc]
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · positivity
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    rw [Real.cos_pi_div_three] at h2
    exact h2
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [htriple, hlow, hcon, sq_nonneg (c - 1 / 2), sq_nonneg (c + 1)]

theorem gate (l : ℕ) (hl : 9 ≤ l) :
    3 < 4 * Real.cos (2 * Real.pi / l) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h9 : Real.cos (2 * Real.pi / 9) ≤ Real.cos (2 * Real.pi / l) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
    · have h9r : (9 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      gcongr
  linarith [cos_two_pi_div_nine_gt]

/-! ### The three wave identities (range form) -/

theorem wave_sum (l : ℕ) (hl : 2 ≤ l) :
    ∑ v ∈ Finset.range l,
      Real.cos ((v : ℝ) * (2 * Real.pi / l)) = 0 := by
  have h := sum_cos_arith l 1 0 (by omega) (by omega) (by omega)
  calc ∑ v ∈ Finset.range l, Real.cos ((v : ℝ) * (2 * Real.pi / l))
      = ∑ v ∈ Finset.range l,
          Real.cos (((1 * v + 0 : ℕ) : ℝ) * (2 * Real.pi / l)) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        norm_num
    _ = 0 := h

theorem wave_norm (l : ℕ) (hl : 3 ≤ l) :
    ∑ v ∈ Finset.range l,
      Real.cos ((v : ℝ) * (2 * Real.pi / l)) ^ 2 = l / 2 := by
  have heven := sum_cos_arith l 2 0 (by omega) (by omega) (by omega)
  have hsq : ∀ v : ℕ, Real.cos ((v : ℝ) * (2 * Real.pi / l)) ^ 2
      = 1 / 2
        + Real.cos (((2 * v + 0 : ℕ) : ℝ) * (2 * Real.pi / l)) / 2 := by
    intro v
    have h := cos_mul_cos' ((v : ℝ) * (2 * Real.pi / l))
      ((v : ℝ) * (2 * Real.pi / l))
    have h1 : (v : ℝ) * (2 * Real.pi / l) - (v : ℝ) * (2 * Real.pi / l)
        = 0 := by ring
    have h2 : (v : ℝ) * (2 * Real.pi / l) + (v : ℝ) * (2 * Real.pi / l)
        = ((2 * v + 0 : ℕ) : ℝ) * (2 * Real.pi / l) := by
      push_cast
      ring
    rw [h1, h2, Real.cos_zero] at h
    nlinarith [h]
  rw [Finset.sum_congr rfl (fun v _ => hsq v), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range]
  have hhalf : ∑ v ∈ Finset.range l,
      Real.cos (((2 * v + 0 : ℕ) : ℝ) * (2 * Real.pi / l)) / 2 = 0 := by
    rw [← Finset.sum_div, heven]
    norm_num
  rw [hhalf, nsmul_eq_mul]
  ring

theorem wave_shift_sum (l : ℕ) (hl : 3 ≤ l) :
    ∑ v ∈ Finset.range l,
        Real.cos ((v : ℝ) * (2 * Real.pi / l))
          * Real.cos (((v + 1 : ℕ) : ℝ) * (2 * Real.pi / l))
      = Real.cos (2 * Real.pi / l) * (l / 2) := by
  have hodd := sum_cos_arith l 2 1 (by omega) (by omega) (by omega)
  have hterm : ∀ v : ℕ,
      Real.cos ((v : ℝ) * (2 * Real.pi / l))
        * Real.cos (((v + 1 : ℕ) : ℝ) * (2 * Real.pi / l))
      = Real.cos (2 * Real.pi / l) / 2
        + Real.cos (((2 * v + 1 : ℕ) : ℝ) * (2 * Real.pi / l)) / 2 := by
    intro v
    have h := cos_mul_cos' (((v + 1 : ℕ) : ℝ) * (2 * Real.pi / l))
      ((v : ℝ) * (2 * Real.pi / l))
    have h1 : ((v + 1 : ℕ) : ℝ) * (2 * Real.pi / l)
        - (v : ℝ) * (2 * Real.pi / l) = 2 * Real.pi / l := by
      push_cast
      ring
    have h2 : ((v + 1 : ℕ) : ℝ) * (2 * Real.pi / l)
        + (v : ℝ) * (2 * Real.pi / l)
        = ((2 * v + 1 : ℕ) : ℝ) * (2 * Real.pi / l) := by
      push_cast
      ring
    rw [h1, h2] at h
    rw [mul_comm (Real.cos ((v : ℝ) * (2 * Real.pi / l)))]
    linarith [h]
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range]
  have hhalf : ∑ v ∈ Finset.range l,
      Real.cos (((2 * v + 1 : ℕ) : ℝ) * (2 * Real.pi / l)) / 2 = 0 := by
    rw [← Finset.sum_div, hodd]
    norm_num
  rw [hhalf, nsmul_eq_mul]
  ring

/-! ### The Cauchy–Schwarz lift on 𝟙^⊥ (local rederivation) -/

theorem cs_dot' {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, pow_two] using h

theorem qG_split' {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (v : Fin n → ℝ) :
    v ⬝ᵥ ((D * D + D) *ᵥ v)
      = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (D *ᵥ v) := by
  have hDe : Dᵀ = D := hD
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec]
  congr 1
  rw [dotProduct_mulVec]
  congr 1
  rw [← vecMul_transpose, hDe]

theorem rayleigh_cap {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsSymm) (ones : Fin n → ℝ)
    (hG : ∀ v : Fin n → ℝ, ones ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (v : Fin n → ℝ) (hv1 : ones ⬝ᵥ v = 0) (hs : 0 < v ⬝ᵥ v) :
    v ⬝ᵥ (D *ᵥ v) ≤ 3 * (v ⬝ᵥ v) := by
  by_contra hcon
  rw [not_le] at hcon
  have hsplit := qG_split' D hD v
  have hcs := cs_dot' v (D *ᵥ v)
  have hGv := hG v hv1
  nlinarith [hcs, hs, hcon, hGv, hsplit,
             sq_nonneg (v ⬝ᵥ (D *ᵥ v) - 3 * (v ⬝ᵥ v)),
             sq_nonneg (v ⬝ᵥ (D *ᵥ v) + 4 * (v ⬝ᵥ v))]

/-! ### THE CHORDLESS BAN -/

set_option maxHeartbeats 2000000 in
/-- A chordless cycle of the cover has length at most 8: given the ⊥𝟙
quotient bound, D symmetric, and an injective cycle indexing with
D = 2 on consecutive pairs and D = 0 on every other pair of cycle
blocks, ℓ ≥ 9 is impossible. -/
theorem chordless_ban {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsSymm)
    (hG : ∀ v : Fin n → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ v = 0 →
          v ⬝ᵥ ((D * D + D) *ᵥ v) ≤ 12 * (v ⬝ᵥ v))
    (l : ℕ) [NeZero l] (hl9 : 9 ≤ l)
    (ι : Fin l → Fin n) (hι : Function.Injective ι)
    (hcyc : ∀ i : Fin l, D (ι i) (ι (i + 1)) = 2)
    (hoff : ∀ i j : Fin l, i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
            D (ι i) (ι j) = 0)
    (hdiag : ∀ i : Fin l, D (ι i) (ι i) = 0) : False := by
  have hl0 : 0 < l := by omega
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl0
  have hsymE : ∀ a b, D a b = D b a := by
    intro a b
    have h := congrFun (congrFun hD b) a
    simpa [Matrix.transpose_apply] using h
  -- Fin value plumbing
  have hval1 : ((1 : Fin l) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hvaladd : ∀ i : Fin l, ((i + 1 : Fin l) : ℕ) = ((i : ℕ) + 1) % l := by
    intro i
    rw [Fin.val_add, hval1]
  have hdisj : ∀ i j : Fin l, j = i + 1 → i = j + 1 → False := by
    intro i j h1 h2
    have ha : (j : ℕ) = ((i : ℕ) + 1) % l := by rw [h1, hvaladd]
    have hb : (i : ℕ) = ((j : ℕ) + 1) % l := by rw [h2, hvaladd]
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_ge ((i : ℕ) + 1) l with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at ha
      rcases Nat.lt_or_ge ((j : ℕ) + 1) l with hd | hd
      · rw [Nat.mod_eq_of_lt hd] at hb
        omega
      · have he : (j : ℕ) + 1 = l := by omega
        rw [he, Nat.mod_self] at hb
        omega
    · have he : (i : ℕ) + 1 = l := by omega
      rw [he, Nat.mod_self] at ha
      have hf : ((j : ℕ) + 1) % l = (j : ℕ) + 1 := by
        apply Nat.mod_eq_of_lt
        omega
      rw [hf] at hb
      omega
  have hone_ne : ∀ i : Fin l, i ≠ i + 1 := by
    intro i hcon
    have := congrArg (Fin.val) hcon
    rw [hvaladd] at this
    have hi := i.isLt
    rcases Nat.lt_or_ge ((i : ℕ) + 1) l with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at this
      omega
    · have he : (i : ℕ) + 1 = l := by omega
      rw [he, Nat.mod_self] at this
      omega
  -- the wave
  set θ : ℝ := 2 * Real.pi / l with hθ
  set w : Fin l → ℝ := fun i => Real.cos ((i : ℕ) * θ) with hw
  have hwmod : ∀ a : ℕ,
      Real.cos (((a % l : ℕ) : ℝ) * θ) = Real.cos ((a : ℝ) * θ) := by
    intro a
    have hdm : a = l * (a / l) + a % l := (Nat.div_add_mod a l).symm
    have hcast : (a : ℝ)
        = (l : ℝ) * ((a / l : ℕ) : ℝ) + ((a % l : ℕ) : ℝ) := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) hdm
    have harg : (a : ℝ) * θ
        = ((a % l : ℕ) : ℝ) * θ + ((a / l : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hθ, hcast]
      field_simp
      ring
    rw [harg]
    have := Real.cos_add_nat_mul_two_pi
      (((a % l : ℕ) : ℝ) * θ) (a / l)
    rw [← this]
  -- wave value at i+1
  have hwsucc : ∀ i : Fin l, w (i + 1)
      = Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * θ) := by
    intro i
    show Real.cos ((((i + 1 : Fin l) : ℕ) : ℝ) * θ) = _
    rw [hvaladd i]
    exact hwmod ((i : ℕ) + 1)
  -- the three identities at the Fin level
  have hsum : ∑ i : Fin l, w i = 0 := by
    have := wave_sum l (by omega)
    rw [hw]
    calc ∑ i : Fin l, Real.cos (((i : Fin l) : ℕ) * θ)
        = ∑ v ∈ Finset.range l, Real.cos ((v : ℝ) * θ) :=
          Fin.sum_univ_eq_sum_range (fun a => Real.cos ((a : ℝ) * θ)) l
      _ = 0 := by rw [hθ]; exact this
  have hnorm : ∑ i : Fin l, w i ^ 2 = l / 2 := by
    have := wave_norm l (by omega)
    rw [hw]
    calc ∑ i : Fin l, Real.cos (((i : Fin l) : ℕ) * θ) ^ 2
        = ∑ v ∈ Finset.range l, Real.cos ((v : ℝ) * θ) ^ 2 :=
          Fin.sum_univ_eq_sum_range (fun a => Real.cos ((a : ℝ) * θ) ^ 2) l
      _ = l / 2 := by rw [hθ]; exact this
  have hS1 : ∑ i : Fin l, w i * w (i + 1)
      = Real.cos θ * (l / 2) := by
    have hcongr : ∀ i : Fin l, w i * w (i + 1)
        = (fun a : ℕ => Real.cos ((a : ℝ) * θ)
            * Real.cos (((a + 1 : ℕ) : ℝ) * θ)) (i : ℕ) := by
      intro i
      rw [hwsucc i]
    rw [Finset.sum_congr rfl (fun i _ => hcongr i)]
    have := wave_shift_sum l (by omega)
    calc ∑ i : Fin l, (fun a : ℕ => Real.cos ((a : ℝ) * θ)
            * Real.cos (((a + 1 : ℕ) : ℝ) * θ)) (i : ℕ)
        = ∑ v ∈ Finset.range l, Real.cos ((v : ℝ) * θ)
            * Real.cos (((v + 1 : ℕ) : ℝ) * θ) :=
          Fin.sum_univ_eq_sum_range
            (fun a => Real.cos ((a : ℝ) * θ)
              * Real.cos (((a + 1 : ℕ) : ℝ) * θ)) l
      _ = Real.cos θ * (l / 2) := by rw [hθ]; exact this
  -- pushforward to Fin n
  set v : Fin n → ℝ := fun x => ∑ i, (if x = ι i then w i else 0) with hv
  have hvat : ∀ i : Fin l, v (ι i) = w i := by
    intro i
    show (∑ j, if ι i = ι j then w j else 0) = w i
    have hcongr : ∀ j : Fin l,
        (if ι i = ι j then w j else 0) = (if i = j then w j else 0) := by
      intro j
      by_cases h : i = j
      · rw [if_pos (congrArg ι h), if_pos h]
      · rw [if_neg (fun hc => h (hι hc)), if_neg h]
    rw [Finset.sum_congr rfl (fun j _ => hcongr j)]
    simp
  have hv0 : ∀ x, x ∉ Finset.univ.image ι → v x = 0 := by
    intro x hx
    show (∑ j, if x = ι j then w j else 0) = 0
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hc
    exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hc.symm⟩)
  have himg : ∀ (g : Fin n → ℝ),
      (∀ x, x ∉ Finset.univ.image ι → g x = 0) →
      ∑ x, g x = ∑ i, g (ι i) := by
    intro g hg
    rw [← Finset.sum_image (fun a _ b _ h => hι h)]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun x _ hx => hg x hx)).symm
  have hones : (fun _ => (1 : ℝ)) ⬝ᵥ v = 0 := by
    have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ v = ∑ x, v x := by
      simp [dotProduct]
    rw [h1, himg v hv0, Finset.sum_congr rfl (fun i _ => hvat i), hsum]
  have hvv : v ⬝ᵥ v = l / 2 := by
    have h1 : v ⬝ᵥ v = ∑ x, v x * v x := by simp [dotProduct]
    have h2 : ∀ x, x ∉ Finset.univ.image ι → v x * v x = 0 := by
      intro x hx
      rw [hv0 x hx]
      ring
    rw [h1, himg _ h2]
    have h3 : ∀ i : Fin l, v (ι i) * v (ι i) = w i ^ 2 := by
      intro i
      rw [hvat i]
      ring
    rw [Finset.sum_congr rfl (fun i _ => h3 i), hnorm]
  have hinner : ∀ x, (D *ᵥ v) x = ∑ j, D x (ι j) * w j := by
    intro x
    have h1 : (D *ᵥ v) x = ∑ y, D x y * v y := by
      simp [mulVec, dotProduct]
    have h2 : ∀ y, y ∉ Finset.univ.image ι → D x y * v y = 0 := by
      intro y hy
      rw [hv0 y hy]
      ring
    rw [h1, himg _ h2]
    exact Finset.sum_congr rfl (fun j _ => by rw [hvat j])
  have hqf : v ⬝ᵥ (D *ᵥ v)
      = ∑ i, ∑ j, w i * (D (ι i) (ι j) * w j) := by
    have h1 : v ⬝ᵥ (D *ᵥ v) = ∑ x, v x * (D *ᵥ v) x := by
      simp [dotProduct]
    have h2 : ∀ x, x ∉ Finset.univ.image ι → v x * (D *ᵥ v) x = 0 := by
      intro x hx
      rw [hv0 x hx]
      ring
    rw [h1, himg _ h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hvat i, hinner (ι i), Finset.mul_sum]
  -- evaluate the quadratic form: only the 2·(consecutive) entries survive
  have hpair : ∀ i j : Fin l, w i * (D (ι i) (ι j) * w j)
      = (if j = i + 1 then 2 * (w i * w (i + 1)) else 0)
        + (if i = j + 1 then 2 * (w (j + 1) * w j) else 0) := by
    intro i j
    by_cases h1 : j = i + 1
    · by_cases h2 : i = j + 1
      · exact (hdisj i j h1 h2).elim
      · rw [if_pos h1, if_neg h2, h1, hcyc i]
        ring
    · by_cases h2 : i = j + 1
      · rw [if_neg h1, if_pos h2, h2]
        have hDji : D (ι (j + 1)) (ι j) = 2 := by
          rw [hsymE]
          exact hcyc j
        rw [hDji]
        ring
      · by_cases h3 : i = j
        · rw [if_neg h1, if_neg h2, ← h3, hdiag i]
          ring
        · rw [if_neg h1, if_neg h2,
              hoff i j (fun hc => h3 hc) (fun hc => h1 hc)
                (fun hc => h2 hc)]
          ring
  have hform : v ⬝ᵥ (D *ᵥ v) = 4 * (Real.cos θ * (l / 2)) := by
    rw [hqf, Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => hpair i j))]
    have hsplit : ∑ i : Fin l, ∑ j : Fin l,
        ((if j = i + 1 then 2 * (w i * w (i + 1)) else 0)
          + (if i = j + 1 then 2 * (w (j + 1) * w j) else 0))
        = (∑ i : Fin l, ∑ j : Fin l,
            (if j = i + 1 then 2 * (w i * w (i + 1)) else 0))
          + ∑ i : Fin l, ∑ j : Fin l,
            (if i = j + 1 then 2 * (w (j + 1) * w j) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)
    rw [hsplit]
    have hfirst : ∑ i : Fin l, ∑ j : Fin l,
        (if j = i + 1 then 2 * (w i * w (i + 1)) else 0)
        = ∑ i : Fin l, 2 * (w i * w (i + 1)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp
    have hsecond : ∑ i : Fin l, ∑ j : Fin l,
        (if i = j + 1 then 2 * (w (j + 1) * w j) else 0)
        = ∑ j : Fin l, 2 * (w (j + 1) * w j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp
    rw [hfirst, hsecond]
    have hswap : ∑ j : Fin l, 2 * (w (j + 1) * w j)
        = ∑ j : Fin l, 2 * (w j * w (j + 1)) := by
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hswap, ← Finset.sum_add_distrib]
    have hcollect : ∀ i : Fin l,
        2 * (w i * w (i + 1)) + 2 * (w i * w (i + 1))
        = 4 * (w i * w (i + 1)) := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hcollect i), ← Finset.mul_sum,
        hS1]
  -- assemble the contradiction
  have hs : 0 < v ⬝ᵥ v := by
    rw [hvv]
    positivity
  have hcap := rayleigh_cap D hD (fun _ => (1 : ℝ)) hG v hones hs
  rw [hform, hvv] at hcap
  have hgate := gate l hl9
  rw [← hθ] at hgate
  nlinarith [hcap, hgate, hlr]

/-! ### The global parity law (Round 9, every skeleton) -/

/-- Off the diagonal, A² + A ≡ MᵀM (mod 2): from the quotient identity
with D = A + 2B substituted, over ℤ. -/
theorem global_parity {k m : ℕ}
    (Mz : Matrix (Fin k) (Fin m) ℤ) (Dz A B : Matrix (Fin m) (Fin m) ℤ)
    (J : Matrix (Fin m) (Fin m) ℤ) (hJ : ∀ u v, J u v = 1)
    (hDAB : Dz = A + 2 • B)
    (hq : Dz * Dz + Dz
      = (6 : ℤ) • J + (12 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)
        - Mzᵀ * Mz)
    (u v : Fin m) (huv : u ≠ v) :
    ((A * A) u v + A u v + (Mzᵀ * Mz) u v) % 2 = 0 := by
  have hexp : Dz * Dz + Dz
      = A * A + A + 2 • (A * B + B * A + 2 • (B * B) + B) := by
    rw [hDAB]
    noncomm_ring
  rw [hexp] at hq
  have h := congrFun (congrFun hq u) v
  have hone : (1 : Matrix (Fin m) (Fin m) ℤ) u v = 0 :=
    Matrix.one_apply_ne huv
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul] at h
  rw [hJ u v, hone] at h
  norm_num at h
  revert h
  generalize (A * A) u v = x
  generalize A u v = y
  generalize (A * B) u v = z1
  generalize (B * A) u v = z2
  generalize (B * B) u v = z3
  generalize B u v = z4
  generalize (Mzᵀ * Mz) u v = t
  intro h
  omega

end FloodHarmonic
