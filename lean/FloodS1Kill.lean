/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodS1Kill.lean — the S1 = (6, 3^7) KILL for the t = 6 flood quotient of a
putative srg(99, 14, 1, 2): the counting contradiction Σ τ = 6 ≠ 7.

Setting: in the S1 = (6, 3^7) configuration the 27 outside vertices split as
one 6-cycle (indicator c6) plus seven 3-sets T 0, …, T 6, and the kernel
strike forces all seven tripod columns M *ᵥ (T i) to be EQUAL (common-τ).
Row sums give 7·τ(p) + s(p) = 12 at each of the 6 cycle points p, where
s(p) = (M *ᵥ c6) p ∈ [0, 6]. Integrality of τ(p) (a 0/1-dot-0/1 count)
forces τ(p) = 1 at every p, hence Σ_p τ(p) = 6. But the μ-count says
𝟙₆ ⬝ᵥ (M *ᵥ T 0) = 7. Contradiction: S1 is dead.

Layer 1 (s1_forcing, s1_dead_core): the integer core, pure omega.
Layer 2 (s1_dead): the vector layer over ℝ connecting to the matrix setting,
including the full integrality bookkeeping (no auxiliary hypotheses).

Self-contained: imports Mathlib only. Zero sorry, zero new axioms.
-/

import Mathlib

open Matrix

namespace FloodS1Kill

/-! ### Layer 1: the integer core -/

/-- Pointwise forcing: 7τ(p) + s(p) = 12 with 0 ≤ s(p) ≤ 6 and τ(p) ≥ 0
forces τ(p) = 1 at every cycle point p. -/
theorem s1_forcing (tau s6 : Fin 6 → ℤ)
    (h0 : ∀ p, 0 ≤ tau p)
    (hs : ∀ p, 0 ≤ s6 p ∧ s6 p ≤ 6)
    (heq : ∀ p, 7 * tau p + s6 p = 12) :
    ∀ p, tau p = 1 := by
  intro p
  have h1 := h0 p
  have h2 := (hs p).1
  have h3 := (hs p).2
  have h4 := heq p
  omega

/-- The S1 kill, integer core: if moreover Σ τ = 7 (the μ-count), we get a
contradiction — the forcing gives Σ τ = 6 · 1 = 6 ≠ 7. -/
theorem s1_dead_core (tau s6 : Fin 6 → ℤ)
    (h0 : ∀ p, 0 ≤ tau p)
    (hs : ∀ p, 0 ≤ s6 p ∧ s6 p ≤ 6)
    (heq : ∀ p, 7 * tau p + s6 p = 12)
    (hsum : (∑ p, tau p) = 7) :
    False := by
  have h1 : ∀ p ∈ (Finset.univ : Finset (Fin 6)), tau p = 1 :=
    fun p _ => s1_forcing tau s6 h0 hs heq p
  have h6 : (∑ p, tau p) = 6 := by
    rw [Finset.sum_congr rfl h1]
    simp
  omega

/-! ### Layer 2: the vector layer over ℝ -/

/-- All-ones vector of length n. -/
def onesN (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Entry of a matrix-vector product as an explicit sum. -/
theorem mulVec_entry {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (p : Fin m) :
    (M *ᵥ v) p = ∑ j, M p j * v j := rfl

/-- A finite sum of terms each equal to 0 or 1 is (the cast of) a natural
number — the integrality input for the τ = 1 forcing. -/
theorem sum01_natcast {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a, f a = 0 ∨ f a = 1) :
    ∃ k : ℕ, s.sum f = (k : ℝ) := by
  classical
  refine ⟨s.sum (fun a => if f a = 1 then (1 : ℕ) else 0), ?_⟩
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rcases hf a with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- THE S1 = (6, 3^7) KILL. M is the 0/1 incidence matrix (6 cycle points ×
27 outside vertices); the seven 3-set indicators T i and the 6-cycle
indicator c6 partition the 27 outside vertices; all seven columns M *ᵥ T i
are equal (common-τ, supplied by the kernel strike); M has row sums 12; and
the μ-count gives 𝟙₆ ⬝ᵥ (M *ᵥ T 0) = 7. Then False: Σ τ = 6 ≠ 7. -/
theorem s1_dead
    (M : Matrix (Fin 6) (Fin 27) ℝ)
    (T : Fin 7 → Fin 27 → ℝ)
    (c6 : Fin 27 → ℝ)
    (hM01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hT01 : ∀ i j, T i j = 0 ∨ T i j = 1)
    (hc601 : ∀ j, c6 j = 0 ∨ c6 j = 1)
    (hc6sum : (∑ j, c6 j) = 6)
    (hpart : (∑ i, T i) + c6 = onesN 27)
    (htau : ∀ i i', M *ᵥ T i = M *ᵥ T i')
    (hM1 : M *ᵥ onesN 27 = (12 : ℝ) • onesN 6)
    (hmu : onesN 6 ⬝ᵥ (M *ᵥ T 0) = 7) :
    False := by
  classical
  set tauv := M *ᵥ T 0 with htauv
  -- Step A: push M through the partition
  have hlin : M *ᵥ (∑ i, T i) = ∑ i, M *ᵥ T i :=
    Matrix.mulVec_sum M Finset.univ T
  have hconst : ∀ i, M *ᵥ T i = tauv :=
    fun i => (htau i 0).trans htauv.symm
  have hfun : (∑ i, M *ᵥ T i) + M *ᵥ c6 = (12 : ℝ) • onesN 6 := by
    rw [← hlin, ← Matrix.mulVec_add, hpart, hM1]
  -- Step B: the pointwise counting equation 7·τ(p) + s(p) = 12
  have hkey : ∀ p, 7 * tauv p + (M *ᵥ c6) p = 12 := by
    intro p
    have h := congrFun hfun p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesN, mul_one] at h
    have hsum_p : (∑ i, M *ᵥ T i) p = 7 * tauv p := by
      rw [Finset.sum_apply]
      have hpt : ∀ i ∈ (Finset.univ : Finset (Fin 7)),
          (M *ᵥ T i) p = tauv p := fun i _ => congrFun (hconst i) p
      rw [Finset.sum_congr rfl hpt, Finset.sum_const]
      simp [nsmul_eq_mul]
    rw [hsum_p] at h
    linarith
  -- Step C: the bounds 0 ≤ s(p) ≤ 6
  have hs_nonneg : ∀ p, 0 ≤ (M *ᵥ c6) p := by
    intro p
    rw [mulVec_entry]
    apply Finset.sum_nonneg
    intro j _
    rcases hM01 p j with h | h <;> rcases hc601 j with h' | h' <;>
      simp [h, h']
  have hs_le6 : ∀ p, (M *ᵥ c6) p ≤ 6 := by
    intro p
    rw [mulVec_entry]
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin 27)),
        M p j * c6 j ≤ c6 j := by
      intro j _
      rcases hM01 p j with h | h <;> rcases hc601 j with h' | h' <;>
        simp [h, h']
    calc (∑ j, M p j * c6 j) ≤ ∑ j, c6 j := Finset.sum_le_sum hle
      _ = 6 := hc6sum
  -- Step D: integrality of τ(p) (a 0/1-dot-0/1 count)
  have htau_nat : ∀ p, ∃ k : ℕ, tauv p = (k : ℝ) := by
    intro p
    have hp : tauv p = ∑ j, M p j * T 0 j := by
      rw [htauv, mulVec_entry]
    rw [hp]
    apply sum01_natcast
    intro j
    rcases hM01 p j with h | h <;> rcases hT01 0 j with h' | h' <;>
      simp [h, h']
  -- Step E: τ(p) = 1 at every cycle point
  have htau1 : ∀ p ∈ (Finset.univ : Finset (Fin 6)), tauv p = 1 := by
    intro p _
    obtain ⟨k, hk⟩ := htau_nat p
    have h1 := hkey p
    have h2 := hs_nonneg p
    have h3 := hs_le6 p
    rw [hk] at h1 ⊢
    have h6 : (6 : ℝ) ≤ 7 * (k : ℝ) := by linarith
    have h12 : 7 * (k : ℝ) ≤ 12 := by linarith
    have h6' : (6 : ℕ) ≤ 7 * k := by exact_mod_cast h6
    have h12' : 7 * k ≤ 12 := by exact_mod_cast h12
    have hk1 : k = 1 := by omega
    rw [hk1]
    norm_num
  -- Step F: Σ τ = 6 versus the μ-count Σ τ = 7
  have hsum6 : (∑ p, tauv p) = (6 : ℝ) := by
    rw [Finset.sum_congr rfl htau1]
    simp
  have hsum7' : (∑ p, tauv p) = (7 : ℝ) := by
    simpa [onesN, dotProduct] using hmu
  have hcontr : (6 : ℝ) = 7 := hsum6.symm.trans hsum7'
  norm_num at hcontr

end FloodS1Kill
