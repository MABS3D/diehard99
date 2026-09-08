/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! Cube-root multiplicities and the Gram step excluding a balanced 3+1
configuration. Phase normalization and the geometric identification of
the shared-column products remain explicit boundary hypotheses. -/

namespace FloodNewEmptyPhases

open Finset BigOperators

/-- Exact cube-root multiplicities. Non-realness supplies the independent
imaginary coefficient; the quadratic relation supplies the real one. -/
theorem six_cube_multiplicities (ζ : ℂ)
    (hζ : ζ ^ 2 = -1 - ζ) (him : ζ.im ≠ 0)
    (a b c : ℕ) (hn : a + b + c = 6)
    (hs : (a : ℂ) + (b : ℂ) * ζ + (c : ℂ) * ζ ^ 2 = 0) :
    a = 2 ∧ b = 2 ∧ c = 2 := by
  rw [hζ] at hs
  have hi := congrArg Complex.im hs
  simp at hi
  have hbc : (b : ℝ) = (c : ℝ) := by
    have hz : ((b : ℝ) - (c : ℝ)) * ζ.im = 0 := by nlinarith [hi]
    rcases mul_eq_zero.mp hz with hh | hh
    · linarith
    · exact False.elim (him hh)
  have hbc' : b = c := by exact_mod_cast hbc
  subst b
  have hs' : (a : ℂ) - (c : ℂ) = 0 := by linear_combination hs
  have hac : a = c := by
    have hh := congrArg Complex.re hs'
    simp at hh
    exact_mod_cast (sub_eq_zero.mp hh)
  omega

/-- The preceding algebraic multiplicity statement applied to an actual
finite set of six common columns, rather than assumed type counts. -/
theorem cube_filter_card_two {V : Type*} (s : Finset V) (f : V → ℂ)
    (ζ : ℂ) (hζ : ζ ^ 2 = -1 - ζ) (him : ζ.im ≠ 0)
    (hs : s.card = 6) (hf : ∀ v ∈ s, f v = 1 ∨ f v = ζ ∨ f v = ζ ^ 2)
    (hzero : ∑ v ∈ s, f v = 0) :
    (s.filter (fun v => f v = 1)).card = 2 ∧
    (s.filter (fun v => f v = ζ)).card = 2 ∧
    (s.filter (fun v => f v = ζ ^ 2)).card = 2 := by
  classical
  have h1 : ζ ≠ 1 := by
    intro hh
    apply him
    rw [hh]
    simp
  have h2 : ζ ^ 2 ≠ 1 := by
    intro hh
    have hi := congrArg Complex.im hζ
    rw [hh] at hi
    simp at hi
    exact him hi
  have h3 : ζ ^ 2 ≠ ζ := by
    intro hh
    have hi := congrArg Complex.im hζ
    rw [hh] at hi
    simp at hi
    apply him
    linarith
  let a := (s.filter (fun v => f v = 1)).card
  let b := (s.filter (fun v => f v = ζ)).card
  let c := (s.filter (fun v => f v = ζ ^ 2)).card
  have hn : a + b + c = 6 := by
    have hp : ∀ v ∈ s, (if f v = 1 then (1 : ℕ) else 0) +
        (if f v = ζ then 1 else 0) + (if f v = ζ ^ 2 then 1 else 0) = 1 := by
      intro v hv
      rcases hf v hv with hh | hh | hh <;> rw [hh] <;>
        simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    have hsum := sum_congr rfl hp
    simpa [sum_add_distrib, hs, a, b, c] using hsum
  have hz : (a : ℂ) + (b : ℂ) * ζ + (c : ℂ) * ζ ^ 2 = 0 := by
    have hp : ∀ v ∈ s, (if f v = 1 then (1 : ℂ) else 0) +
        (if f v = ζ then 1 else 0) * ζ +
        (if f v = ζ ^ 2 then 1 else 0) * ζ ^ 2 = f v := by
      intro v hv
      rcases hf v hv with hh | hh | hh <;> rw [hh] <;>
        simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    have hsum := sum_congr rfl hp
    rw [hzero] at hsum
    simp only [sum_add_distrib, ← sum_mul] at hsum
    simpa [a, b, c] using hsum
  exact six_cube_multiplicities ζ hζ him a b c hn hz

variable {J : Type*} [Fintype J]

def gram (x y : J → ℂ) : ℂ := ∑ j, x j * star (y j)

/-- A fourth row, with zero column sums, has inner product -1 with the
first row when that row has norm squared 3 and the other two products -1.
Applying this theorem three times gives the full 3+1 Gram step. -/
theorem fourth_row_gram (x y z w : J → ℂ)
    (hcolumns : ∀ j, w j = -(x j + y j + z j))
    (hxx : gram x x = 3) (hyx : gram y x = -1) (hzx : gram z x = -1) :
    gram w x = -1 := by
  have hh : gram w x = -(gram x x + gram y x + gram z x) := by
    unfold gram
    calc
      _ = ∑ j, -(x j * star (x j) + y j * star (x j) + z j * star (x j)) := by
        apply sum_congr rfl
        intro j _
        rw [hcolumns]
        ring
      _ = _ := by simp [sum_add_distrib]
  rw [hh, hxx, hyx, hzx]
  ring

/-- A single cube root cannot cancel twice another one. This is the
cross-pair overflow, proved from the root equations rather than assumed. -/
theorem no_double_root_cancellation (ζ t : ℂ)
    (hζ : ζ ^ 2 = -1 - ζ) (him : ζ.im ≠ 0)
    (ht : t = 1 ∨ t = ζ ∨ t = ζ ^ 2)
    (hs : 2 * ζ + t = 0) : False := by
  rcases ht with rfl | rfl | rfl
  · have hi := congrArg Complex.im hs
    simp at hi
    apply him
    linarith
  · have hi := congrArg Complex.im hs
    simp at hi
    apply him
    linarith
  · rw [hζ] at hs
    have hi := congrArg Complex.im hs
    simp at hi
    apply him
    linarith

/-- The actual cross-line orthogonality equation contradicts the Gram
forced by the balanced 3+1 rows. The three complete products are
1,ζ,ζ and the one other common column contributes `extra`.
The contradictory value is derived, rather than assumed forbidden. -/
theorem balanced_three_plus_one_impossible (x y z w : J → ℂ)
    (hcolumns : ∀ j, w j = -(x j + y j + z j))
    (hxx : gram x x = 3) (hyx : gram y x = -1) (hzx : gram z x = -1)
    (ζ extra : ℂ) (hζ : ζ ^ 2 = -1 - ζ) (him : ζ.im ≠ 0)
    (hextra : extra = 1 ∨ extra = ζ ∨ extra = ζ ^ 2)
    (horthogonal : 1 + 2 * ζ + gram w x + extra = 0) : False := by
  have hh := fourth_row_gram x y z w hcolumns hxx hyx hzx
  rw [hh] at horthogonal
  have hz : 2 * ζ + extra = 0 := by linear_combination horthogonal
  exact no_double_root_cancellation ζ extra hζ him hextra hz

end FloodNewEmptyPhases
