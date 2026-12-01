/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! The sign-counting step in the f=1 independent-triple obstruction.
No quotient-to-sign-vector reduction is asserted in this file. -/

namespace FloodNewF1

open Finset BigOperators
open Matrix
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-- The orthogonality step directly from the E,C matrix identity.
The support identification of the two difference vectors is a later,
separate combinatorial step. -/
theorem quotient_difference_orthogonality
    {B P : Type*} [Fintype B] [Fintype P] [DecidableEq B]
    (E : Matrix B B ℝ) (C : Matrix P B ℝ) (x y : B → ℝ)
    (hsym : E.transpose = E)
    (hquad : E * E + E = (12 : ℝ) • (1 : Matrix B B ℝ) +
      (4 : ℝ) • (Matrix.of fun (_ : B) (_ : B) => (1 : ℝ)) - C.transpose * C)
    (hCy : C *ᵥ y = 0) (hysum : ∑ i, y i = 0)
    (hxy : dotProduct x y = 0)
    (hxEy : dotProduct x (E *ᵥ y) = 0) :
    dotProduct (E *ᵥ x) (E *ᵥ y) = 0 := by
  have hJ : (Matrix.of fun (_ : B) (_ : B) => (1 : ℝ)) *ᵥ y = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, hysum]
  have he := congrArg (fun A : Matrix B B ℝ => A *ᵥ y) hquad
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hCy, Matrix.mulVec_zero,
    hJ, smul_zero, add_zero, sub_zero] at he
  have hd := congrArg (fun v : B → ℝ => dotProduct x v) he
  simp only [dotProduct_add, dotProduct_smul, hxy, hxEy, add_zero, smul_zero] at hd
  have ht := Matrix.dotProduct_transpose_mulVec E x (E *ᵥ y)
  rw [hsym] at ht
  calc
    dotProduct (E *ᵥ x) (E *ᵥ y) = dotProduct (E *ᵥ y) (E *ᵥ x) :=
      dotProduct_comm _ _
    _ = dotProduct x (E *ᵥ (E *ᵥ y)) := ht.symm
    _ = 0 := hd

private theorem sign_indicator (a x : ℤ)
    (ha : a = 1 ∨ a = -1) (hx : x = 1 ∨ x = -1) :
    (if x = a then (2 : ℤ) else 0) = 1 + a * x := by
  rcases ha with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num

/-- A genuine two-block fibre calculation: when the two normalized
columns have the same type, their contribution to that type is even. -/
theorem paired_type_count {L : Type*} [DecidableEq L]
    (self : Finset L) (kind : L × Bool → Fin 4)
    (hpair : ∀ l ∈ self, kind (l, false) = kind (l, true)) (t : Fin 4) :
    ((self.product (univ : Finset Bool)).filter (fun v => kind v = t)).card =
      2 * (self.filter (fun l => kind (l, false) = t)).card := by
  have heq : (self.product (univ : Finset Bool)).filter (fun v => kind v = t) =
      (self.filter (fun l => kind (l, false) = t)).product univ := by
    ext ⟨l, b⟩
    by_cases hl : l ∈ self
    · have hp := hpair l hl
      cases b <;> simp [hl, hp]
    · simp [hl]
  rw [heq]
  simp [Finset.card_product, Nat.mul_comm]

omit [DecidableEq V] in
/-- The four sign types are determined by the two row sums and their product sum. -/
theorem sign_type_card_identity (s : Finset V) (f g : V → ℤ)
    (hf : ∀ v ∈ s, f v = 1 ∨ f v = -1)
    (hg : ∀ v ∈ s, g v = 1 ∨ g v = -1)
    (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    4 * ((s.filter (fun v => f v = a ∧ g v = b)).card : ℤ) =
      (s.card : ℤ) + a * (∑ v ∈ s, f v) + b * (∑ v ∈ s, g v) +
        (a * b) * (∑ v ∈ s, f v * g v) := by
  have hp : ∀ v ∈ s,
      (4 : ℤ) * (if f v = a ∧ g v = b then 1 else 0) =
        1 + a * f v + b * g v + (a * b) * (f v * g v) := by
    intro v hv
    have h₁ := sign_indicator a (f v) ha (hf v hv)
    have h₂ := sign_indicator b (g v) hb (hg v hv)
    have hm : (4 : ℤ) * (if f v = a ∧ g v = b then 1 else 0) =
        (if f v = a then 2 else 0) * (if g v = b then 2 else 0) := by
      by_cases hfa : f v = a <;> by_cases hgb : g v = b <;> simp [hfa, hgb]
    rw [hm, h₁, h₂]
    ring
  have hsum := sum_congr rfl hp
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hind : (∑ v ∈ s, (if f v = a ∧ g v = b then (1 : ℤ) else 0)) =
      ((s.filter (fun v => f v = a ∧ g v = b)).card : ℤ) := by
    simp
  rw [hind] at hsum
  simpa using hsum

/-- Orthogonality of the normalized sign rows forces every one of the
four sign types to occur exactly three times among twelve columns. -/
theorem sign_type_card_three (s : Finset V) (f g : V → ℤ)
    (hs : s.card = 12)
    (hf : ∀ v ∈ s, f v = 1 ∨ f v = -1)
    (hg : ∀ v ∈ s, g v = 1 ∨ g v = -1)
    (hfs : ∑ v ∈ s, f v = 0)
    (hgs : ∑ v ∈ s, g v = 0)
    (hfg : ∑ v ∈ s, f v * g v = 0)
    (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (s.filter (fun v => f v = a ∧ g v = b)).card = 3 := by
  have h := sign_type_card_identity s f g hf hg a b ha hb
  rw [hs, hfs, hgs, hfg] at h
  omega

/-- Fibre pairing gives an even contribution from self-matched fibres.
If every sign type has three columns, each type needs a cross column.
The Finset partition identity then forces at least four cross columns. -/
theorem four_cross_columns (cross : Finset V) (kind : V → Fin 4)
    (selfCount : Fin 4 → ℕ)
    (hcount : ∀ t, 3 = 2 * selfCount t +
      (cross.filter (fun v => kind v = t)).card) :
    4 ≤ cross.card := by
  have hone : ∀ t : Fin 4,
      1 ≤ (cross.filter (fun v => kind v = t)).card := by
    intro t
    have ht := hcount t
    omega
  have hsum : (∑ t : Fin 4, (cross.filter (fun v => kind v = t)).card) =
      cross.card := by
    simpa using sum_card_fiberwise_eq_card_filter cross (univ : Finset (Fin 4)) kind
  have hh := sum_le_sum (fun (t : Fin 4) (_ : t ∈ univ) => hone t)
  simpa [hsum] using hh

/-- Combined parity obstruction. The explicit `hdecomp` hypothesis is
the fibre partition: self-matched fibres contribute two equal columns.
The geometric proof producing it from the quotient matrices is not hidden
inside this theorem. -/
theorem two_cross_fibres {L : Type*} (s cross : Finset V)
    (crossFibres : Finset L) (f g : V → ℤ)
    (hs : s.card = 12)
    (hf : ∀ v ∈ s, f v = 1 ∨ f v = -1)
    (hg : ∀ v ∈ s, g v = 1 ∨ g v = -1)
    (hfs : ∑ v ∈ s, f v = 0)
    (hgs : ∑ v ∈ s, g v = 0)
    (hfg : ∑ v ∈ s, f v * g v = 0)
    (a b : Fin 4 → ℤ)
    (ha : ∀ t, a t = 1 ∨ a t = -1)
    (hb : ∀ t, b t = 1 ∨ b t = -1)
    (kind : V → Fin 4) (selfCount : Fin 4 → ℕ)
    (hdecomp : ∀ t,
      (s.filter (fun v => f v = a t ∧ g v = b t)).card =
        2 * selfCount t + (cross.filter (fun v => kind v = t)).card)
    (hdouble : cross.card = 2 * crossFibres.card) :
    2 ≤ crossFibres.card := by
  have hc : ∀ t, 3 = 2 * selfCount t +
      (cross.filter (fun v => kind v = t)).card := by
    intro t
    rw [← hdecomp t]
    exact (sign_type_card_three s f g hs hf hg hfs hgs hfg
      (a t) (b t) (ha t) (hb t)).symm
  have hh := four_cross_columns cross kind selfCount hc
  omega

end FloodNewF1
