/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
Exact sum-of-squares saturation for the four closed pure hubs, and the
phase-alignment consequence in the singleton/quad double-triangle grid.
The matrix-to-moment and graph-to-capacity bridges are stated explicitly
as hypotheses. No list of phase assignments is generated.
-/

namespace FloodNewP1

open Finset

/-- The 20 external vertices of the quotient all receive weight two from the pure hubs. -/
theorem pure_saturation {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (q : ι → ℤ) (hcard : W.card = 20)
    (hfirst : ∑ w ∈ W, q w = 40)
    (hsecond : ∑ w ∈ W, q w ^ 2 = 80) :
    ∀ w ∈ W, q w = 2 := by
  have hsum : ∑ w ∈ W, (q w - 2) ^ 2 = 0 := by
    have heq : (∑ w ∈ W, (q w - 2) ^ 2) =
        (∑ w ∈ W, q w ^ 2) - 4 * (∑ w ∈ W, q w) + 4 * W.card := by
      simp_rw [show ∀ n : ℤ, (n - 2) ^ 2 = n ^ 2 - 4 * n + 4 by
        intro n; ring]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul]
      ring
    rw [heq, hfirst, hsecond, hcard]
    norm_num
  intro w hw
  have hle : (q w - 2) ^ 2 ≤ ∑ v ∈ W, (q v - 2) ^ 2 :=
    single_le_sum (fun v _ => sq_nonneg (q v - 2)) hw
  rw [hsum] at hle
  nlinarith [sq_nonneg (q w - 2)]

/-- Derivation of the saturation directly from the pure-hub Gram identity. -/
theorem pure_saturation_from_gram {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Finset ι) (W : Finset κ) (K : ι → ι → ℤ) (Z : ι → κ → ℤ)
    (hA : A.card = 4) (hW : W.card = 20)
    (hK : ∀ i ∈ A, ∑ j ∈ A, K i j = 3)
    (hZ : ∀ i ∈ A, ∑ w ∈ W, Z i w = 10)
    (hgram : ∀ i ∈ A, ∀ j ∈ A,
      (∑ w ∈ W, Z i w * Z j w) =
        (if i = j then 12 else 0) + 5 -
          (∑ k ∈ A, K i k * K k j) - K i j) :
    ∀ w ∈ W, (∑ i ∈ A, Z i w) = 2 := by
  have hKsq : ∀ i ∈ A, (∑ j ∈ A, ∑ k ∈ A, K i k * K k j) = 9 := by
    intro i hi
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      (∑ k ∈ A, K i k * ∑ j ∈ A, K k j) =
          ∑ k ∈ A, K i k * 3 := by
        apply sum_congr rfl
        intro k hk
        rw [hK k hk]
      _ = 9 := by rw [← sum_mul, hK i hi]; norm_num
  have hG : ∀ i ∈ A, (∑ j ∈ A, ∑ w ∈ W, Z i w * Z j w) = 20 := by
    intro i hi
    calc
      (∑ j ∈ A, ∑ w ∈ W, Z i w * Z j w) =
          ∑ j ∈ A, ((if i = j then (12 : ℤ) else 0) + 5 -
            (∑ k ∈ A, K i k * K k j) - K i j) :=
        sum_congr rfl (fun j hj => hgram i hi j hj)
      _ = 20 := by
        rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hKsq i hi, hK i hi]
        simp [hi, hA]
  have hfirst : (∑ w ∈ W, ∑ i ∈ A, Z i w) = 40 := by
    rw [sum_comm]
    calc
      (∑ i ∈ A, ∑ w ∈ W, Z i w) = ∑ _i ∈ A, (10 : ℤ) :=
        sum_congr rfl hZ
      _ = 40 := by simp [hA]
  have hexpand : (∑ w ∈ W, (∑ i ∈ A, Z i w) ^ 2) =
      ∑ i ∈ A, ∑ j ∈ A, ∑ w ∈ W, Z i w * Z j w := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have hsecond : (∑ w ∈ W, (∑ i ∈ A, Z i w) ^ 2) = 80 := by
    rw [hexpand]
    calc
      (∑ i ∈ A, ∑ j ∈ A, ∑ w ∈ W, Z i w * Z j w) =
          ∑ _i ∈ A, (20 : ℤ) := sum_congr rfl hG
      _ = 80 := by simp [hA]
  exact pure_saturation W (fun w => ∑ i ∈ A, Z i w) hW hfirst hsecond

theorem phase_sum_zero : (∑ r : ZMod 3, r) = 0 := by
  have hbij : Function.Bijective (fun r : ZMod 3 => -r) := by
    constructor
    · intro a b h
      simpa using congrArg Neg.neg h
    · intro a
      exact ⟨-a, neg_neg a⟩
  have h := hbij.sum_comp (fun r : ZMod 3 => r)
  rw [sum_neg_distrib] at h
  have htwo : (2 : ZMod 3) * (∑ r : ZMod 3, r) = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp htwo).resolve_left (by
    change ¬ ((2 : ℕ) : ZMod 3) = 0
    rw [ZMod.natCast_eq_zero_iff]
    omega)

/-- First moment of a phase function, expressed using its actual finite fibers. -/
theorem phase_fiber_sum (t : ZMod 3 → ZMod 3) :
    (∑ r, t r) =
      ∑ δ : ZMod 3, (((univ.filter (fun r => t r = δ)).card : ℕ) : ZMod 3) * δ := by
  calc
    (∑ r, t r) =
        ∑ r : ZMod 3, ∑ δ : ZMod 3, if t r = δ then δ else 0 := by
      apply sum_congr rfl
      intro r _
      simp
    _ = ∑ δ : ZMod 3, ∑ r : ZMod 3, if t r = δ then δ else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro δ _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]

/--
Equation (3) of the grid-phase note plus distinct roots of the decorated
triangle forces the anchor phase to vanish.

Here r labels the decorated cycle and t r is its phase relative to U.
Distinct roots mean injectivity of r ↦ r-t r. The capacities are equalities
of actual integer cardinalities, not just congruences.
-/
theorem singleton_anchor_aligned (t : ZMod 3 → ZMod 3) (α : ZMod 3)
    (hcapacity : ∀ δ : ZMod 3,
      (((univ.filter (fun r => t r = δ)).card : ℕ) : ℤ) =
        1 + (if δ = 0 then 1 else 0) - (if δ = α then 1 else 0))
    (hroots : Function.Injective (fun r : ZMod 3 => r - t r)) :
    α = 0 := by
  have hc : ∀ δ : ZMod 3,
      (((univ.filter (fun r => t r = δ)).card : ℕ) : ZMod 3) =
        1 + (if δ = 0 then 1 else 0) - (if δ = α then 1 else 0) := by
    intro δ
    have h := congrArg (fun z : ℤ => (z : ZMod 3)) (hcapacity δ)
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_zero, apply_ite] using h
  have hmoment : (∑ r, t r) = -α := by
    rw [phase_fiber_sum]
    simp_rw [hc, sub_mul, add_mul, one_mul, ite_mul, one_mul, zero_mul]
    simp only [sum_sub_distrib, sum_add_distrib]
    simp [phase_sum_zero]
  have hbij : Function.Bijective (fun r : ZMod 3 => r - t r) :=
    ⟨hroots, Finite.surjective_of_injective hroots⟩
  have hsum := hbij.sum_comp (fun r : ZMod 3 => r)
  simp only [sum_sub_distrib, phase_sum_zero, hmoment] at hsum
  simpa using hsum

end FloodNewP1
