/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

open Matrix Finset

namespace FloodCharacterBlocks

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]

def H (G : Matrix P P ℂ) (Y : Matrix P B ℂ) (F : Matrix B B ℂ) :
    Matrix (P ⊕ B) (P ⊕ B) ℂ :=
  Matrix.fromBlocks (G - 1) Y Y.conjTranspose F

theorem expand (G : Matrix P P ℂ) (Y : Matrix P B ℂ) (F : Matrix B B ℂ) :
    H G Y F * H G Y F + H G Y F - (12:ℂ) • 1 =
      Matrix.fromBlocks
        (G * G - G + Y * Y.conjTranspose - (12:ℂ) • 1)
        (G * Y + Y * F)
        (Y.conjTranspose * G + F * Y.conjTranspose)
        (Y.conjTranspose * Y + F * F + F - (12:ℂ) • 1) := by
  unfold H
  rw [sub_eq_add_neg, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    module
  · simp only [Matrix.sub_mul, Matrix.one_mul, smul_zero, neg_zero, add_zero]
    module
  · simp only [Matrix.mul_sub, Matrix.mul_one, smul_zero, neg_zero, add_zero]
    module
  · module

/-- All three character block identities follow from the full character
equation. No independent mixed or bottom equation is smuggled into a premise. -/
theorem block_equations (G : Matrix P P ℂ) (Y : Matrix P B ℂ) (F : Matrix B B ℂ)
    (h : H G Y F * H G Y F + H G Y F = (12:ℂ) • 1) :
    Y * Y.conjTranspose = (12:ℂ) • 1 + G - G * G ∧
    Y * F = -(G * Y) ∧
    F * F + F = (12:ℂ) • 1 - Y.conjTranspose * Y := by
  have he : H G Y F * H G Y F + H G Y F - (12:ℂ) • 1 = 0 := sub_eq_zero.mpr h
  rw [expand] at he
  have hz : (0 : Matrix (P ⊕ B) (P ⊕ B) ℂ) =
      Matrix.fromBlocks 0 0 0 0 := by ext i j; cases i <;> cases j <;> rfl
  rw [hz, Matrix.fromBlocks_inj] at he
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    calc
      Y * Y.conjTranspose - ((12:ℂ) • 1 + G - G * G) =
          G * G - G + Y * Y.conjTranspose - (12:ℂ) • 1 := by module
      _ = 0 := he.1
  · exact eq_neg_of_add_eq_zero_right he.2.1
  · apply sub_eq_zero.mp
    calc
      F * F + F - ((12:ℂ) • 1 - Y.conjTranspose * Y) =
          Y.conjTranspose * Y + F * F + F - (12:ℂ) • 1 := by module
      _ = 0 := he.2.2.2

theorem single_matching_phase {T : Type*} [Fintype T] [DecidableEq T]
    (χ : T → ℂ) (a : T) :
    ∑ t, (if t = a then (1:ℂ) else 0) * χ t = χ a := by simp

theorem double_matching_phase {T : Type*} [Fintype T] [DecidableEq T]
    (χ : T → ℂ) (hχ : ∑ t, χ t = 0) (a : T) :
    ∑ t, (if t = a then (0:ℂ) else 1) * χ t = -χ a := by
  have he : (∑ t, (if t = a then (0:ℂ) else 1) * χ t) + χ a = 0 := by
    rw [← single_matching_phase χ a, ← Finset.sum_add_distrib]
    convert hχ using 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = a <;> simp [ht]
  linear_combination he

theorem triangle_phase (χ : ZMod 3 → ℂ) (hχ : ∑ t, χ t = 0)
    (hzero : χ 0 = 1) :
    ∑ t, (if t = 0 then (0:ℂ) else 1) * χ t = -1 := by
  simpa [hzero] using double_matching_phase χ hχ 0

end FloodCharacterBlocks

#print axioms FloodCharacterBlocks.block_equations
#print axioms FloodCharacterBlocks.double_matching_phase
