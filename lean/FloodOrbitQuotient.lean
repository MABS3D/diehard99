/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Exact quotient and Fourier transfer for a cyclic orbit presentation.
The representation is an explicit block-circulant matrix on I × ZMod 3.
Intertwining is proved from that definition, not assumed as a spectral bridge.
-/

open Finset Matrix


namespace FloodOrbitQuotient

variable {I : Type*} [Fintype I] [DecidableEq I]

def circulant (f : I → I → ZMod 3 → ℂ) : Matrix (I × ZMod 3) (I × ZMod 3) ℂ :=
  fun u v => f u.1 v.1 (v.2 - u.2)

def characterBlock (f : I → I → ZMod 3 → ℂ) (χ : AddChar (ZMod 3) ℂ) :
    Matrix I I ℂ := fun i j => ∑ t, f i j t * χ t

def embedding (χ : AddChar (ZMod 3) ℂ) : Matrix (I × ZMod 3) I ℂ :=
  fun u j => if u.1 = j then χ u.2 else 0

theorem embedding_mul (χ : AddChar (ZMod 3) ℂ) (B : Matrix I I ℂ)
    (i : I) (t : ZMod 3) (j : I) :
    (embedding (I := I) χ * B : Matrix (I × ZMod 3) I ℂ) (i,t) j = χ t * B i j := by
  classical
  simp [Matrix.mul_apply, embedding]

theorem embedding_injective (χ : AddChar (ZMod 3) ℂ)
    (B C : Matrix I I ℂ)
    (h : (embedding χ * B : Matrix (I × ZMod 3) I ℂ) = embedding χ * C) : B = C := by
  ext i j
  have hi := congrFun (congrFun h (i,0)) j
  simpa [embedding_mul] using hi

theorem shifted_character_sum (χ : AddChar (ZMod 3) ℂ)
    (f : ZMod 3 → ℂ) (s : ZMod 3) :
    (∑ t, f (t-s) * χ t) = χ s * ∑ t, f t * χ t := by
  calc
    (∑ t, f (t-s) * χ t) = ∑ t, f t * χ (t+s) := by
      simpa using (Equiv.sum_comp (Equiv.addRight s) (fun t => f (t-s) * χ t)).symm
    _ = χ s * ∑ t, f t * χ t := by
      simp only [χ.map_add_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring

/-- The full block-circulant matrix intertwines the character embedding. -/
theorem intertwining (f : I → I → ZMod 3 → ℂ)
    (χ : AddChar (ZMod 3) ℂ) :
    (circulant f * embedding χ : Matrix (I × ZMod 3) I ℂ) =
      embedding χ * characterBlock f χ := by
  ext u j
  rcases u with ⟨i,s⟩
  rw [embedding_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, circulant, embedding]
  have hsum : (∑ x : I, ∑ t : ZMod 3,
      f i x (t-s) * (if x = j then χ t else 0)) =
      ∑ t : ZMod 3, f i j (t-s) * χ t := by
    simp
  rw [hsum]
  exact shifted_character_sum χ (f i j) s

theorem ones_embedding (χ : AddChar (ZMod 3) ℂ) :
    ((Matrix.of (fun _ _ => (1:ℂ)) : Matrix (I × ZMod 3) (I × ZMod 3) ℂ) *
      embedding χ : Matrix (I × ZMod 3) I ℂ) =
      Matrix.of (fun _ _ => ∑ t : ZMod 3, χ t) := by
  ext u j
  simp [Matrix.mul_apply, embedding, Fintype.sum_prod_type]

/-- Transfer of the graph equation to any cyclic character. -/
theorem transfer (f : I → I → ZMod 3 → ℂ)
    (χ : AddChar (ZMod 3) ℂ)
    (hA : circulant f * circulant f + circulant f =
      (12:ℂ) • 1 + (2:ℂ) • (Matrix.of fun _ _ => 1)) :
    characterBlock f χ * characterBlock f χ + characterBlock f χ =
      (12:ℂ) • 1 +
        (2 * ∑ t : ZMod 3, χ t) • (Matrix.of fun _ _ => 1) := by
  apply embedding_injective χ
  have h := congrArg (fun X => (X * embedding χ : Matrix (I × ZMod 3) I ℂ)) hA
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  rw [Matrix.mul_assoc, intertwining, ← Matrix.mul_assoc, intertwining,
    Matrix.mul_assoc, ones_embedding] at h
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [h]
  congr 1
  by_cases hc : χ = 1
  · subst χ
    ext u j
    simp [Matrix.mul_apply, embedding, Matrix.smul_apply]
  · ext u j
    simp [AddChar.sum_eq_zero_of_ne_one hc, Matrix.smul_apply]

theorem nontrivial_character_equation (f : I → I → ZMod 3 → ℂ)
    (χ : AddChar (ZMod 3) ℂ) (hχ : χ ≠ 1)
    (hA : circulant f * circulant f + circulant f =
      (12:ℂ) • 1 + (2:ℂ) • (Matrix.of fun _ _ => 1)) :
    characterBlock f χ * characterBlock f χ + characterBlock f χ = (12:ℂ) • 1 := by
  simpa [AddChar.sum_eq_zero_of_ne_one hχ] using transfer f χ hA

/-- The trivial character recovers the real quotient identity's coefficient 6. -/
theorem trivial_character_equation (f : I → I → ZMod 3 → ℂ)
    (hA : circulant f * circulant f + circulant f =
      (12:ℂ) • 1 + (2:ℂ) • (Matrix.of fun _ _ => 1)) :
    characterBlock f 1 * characterBlock f 1 + characterBlock f 1 =
      (12:ℂ) • 1 + (6:ℂ) • (Matrix.of fun _ _ => 1) := by
  convert transfer f 1 hA using 1 <;> norm_num

end FloodOrbitQuotient

#print axioms FloodOrbitQuotient.intertwining
#print axioms FloodOrbitQuotient.nontrivial_character_equation
#print axioms FloodOrbitQuotient.trivial_character_equation
