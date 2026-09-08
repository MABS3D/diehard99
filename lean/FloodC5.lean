/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodC5.lean — EVERY 5-CYCLE CARRIES AT MOST ONE CHORD (Round 9,
flood-spectrum.tex Theorem c5, part (I)), kernel-verified.

Mechanism: two distinct chords of a 5-cycle always stand at chord-index
distance 1 or 2 on ℤ/5; in either configuration some pair of cycle
blocks carries two-step walk weight + direct weight exceeding the
entrywise cap 6 of the quotient identity:
  shared-endpoint chords (distance 2): 4 + 2 + 1 = 7 > 6;
  crossing chords (distance 1): 4 + 2 + 2 = 8 > 6.
All ℤ/5 index arithmetic is discharged by `decide`.  Hypotheses are the
(2,2) block identity (block22's output), symmetry, nonnegativity, and
the cycle structure.  No sorry, standard axioms only.
-/

import Mathlib

open Matrix Finset

namespace FloodC5

/-- All-ones matrix. -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- The entrywise identity, off-diagonal (local copy). -/
theorem path_mass_exact {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (u v : Fin m) (huv : u ≠ v) :
    (D * D) u v + D u v = 6 - ∑ p, M p u * M p v := by
  have h := congrFun (congrFun hq u) v
  simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
         Matrix.smul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
         smul_eq_mul, Matrix.one_apply_ne huv] using h

/-! Pure ℤ/5 index facts, discharged once by `decide` (closed statements,
free of the matrix context). -/

private theorem fin5_ne_add2 : ∀ a : Fin 5, a ≠ a + 2 := by decide
private theorem fin5_ne_add3 : ∀ a : Fin 5, a ≠ a + 3 := by decide
private theorem fin5_add1_ne_add4 : ∀ a : Fin 5, a + 1 ≠ a + 4 := by decide
private theorem fin5_add4_ne_add2 : ∀ a : Fin 5, a + 4 ≠ a + 2 := by decide
private theorem fin5_add4_ne_add1 : ∀ a : Fin 5, a + 4 ≠ a + 1 := by decide
private theorem fin5_add2_ne_add1 : ∀ a : Fin 5, a + 2 ≠ a + 1 := by decide
private theorem fin5_cases : ∀ a b : Fin 5, a ≠ b →
    b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 := by decide
private theorem fin5_back2 : ∀ a : Fin 5, a = (a + 3) + 2 := by decide
private theorem fin5_back1 : ∀ a : Fin 5, a = (a + 4) + 1 := by decide

section Cycle

variable {k m : ℕ}
  (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
  (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
  (hD : D.IsSymm) (hMnn : ∀ p b, 0 ≤ M p b) (hDnn : ∀ a b, 0 ≤ D a b)
  (ι : Fin 5 → Fin m) (hι : Function.Injective ι)
  (hcyc : ∀ i : Fin 5, D (ι i) (ι (i + 1)) = 2)

include hq hD hMnn hDnn hι hcyc in
/-- Shared-endpoint case: chords at positions i and i+2 (sharing the
block ι(i+2)) overflow the walk cap at the pair (ι i, ι(i+2)):
4 + 2 + 1 = 7 > 6. -/
theorem shared_case (i : Fin 5)
    (hchi : 1 ≤ D (ι i) (ι (i + 2)))
    (hchj : 1 ≤ D (ι (i + 2)) (ι (i + 2 + 2))) : False := by
  have hsymE : ∀ a b, D a b = D b a := by
    intro a b
    have h := congrFun (congrFun hD b) a
    simpa [Matrix.transpose_apply] using h
  have h11 : ∀ j : Fin 5, j + 1 + 1 = j + 2 := by decide
  have h22 : ∀ j : Fin 5, j + 2 + 2 = j + 4 := by decide
  have h41 : ∀ j : Fin 5, j + 4 + 1 = j := by decide
  -- the two endpoint blocks are distinct
  have hne02 : ι i ≠ ι (i + 2) := hι.ne (fin5_ne_add2 i)
  have hex := path_mass_exact M D hq (ι i) (ι (i + 2)) hne02
  -- walk through ι(i+1): weight 4
  have hw1 : D (ι i) (ι (i + 1)) * D (ι (i + 1)) (ι (i + 2)) = 4 := by
    have ha := hcyc i
    have hb := hcyc (i + 1)
    rw [h11 i] at hb
    rw [ha, hb]
    norm_num
  -- walk through ι(i+4): weight ≥ 2 (cycle edge times the second chord)
  have hw2 : 2 ≤ D (ι i) (ι (i + 4)) * D (ι (i + 4)) (ι (i + 2)) := by
    have ha : D (ι i) (ι (i + 4)) = 2 := by
      have hb := hcyc (i + 4)
      rw [h41 i] at hb
      rw [hsymE]
      exact hb
    have hb : 1 ≤ D (ι (i + 4)) (ι (i + 2)) := by
      rw [hsymE]
      rw [← h22 i]
      exact hchj
    nlinarith [hb]
  -- the two intermediates are distinct
  have hne14 : ι (i + 1) ≠ ι (i + 4) := hι.ne (fin5_add1_ne_add4 i)
  -- subset sum of the walk total
  have hsub : ∑ y ∈ ({ι (i + 1), ι (i + 4)} : Finset (Fin m)),
      D (ι i) y * D y (ι (i + 2))
      ≤ ∑ y, D (ι i) y * D y (ι (i + 2)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    exact mul_nonneg (hDnn _ _) (hDnn _ _)
  rw [Finset.sum_pair hne14, hw1] at hsub
  have hDD : (D * D) (ι i) (ι (i + 2))
      = ∑ y, D (ι i) y * D y (ι (i + 2)) := by
    rw [Matrix.mul_apply]
  have hM : 0 ≤ ∑ p, M p (ι i) * M p (ι (i + 2)) :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (hMnn _ _) (hMnn _ _))
  rw [hDD] at hex
  linarith

include hq hD hMnn hDnn hι hcyc in
/-- Crossing case: chords at positions i and i+1 overflow the walk cap
at the pair (ι i, ι(i+3)): 4 + 2 + 2 = 8 > 6. -/
theorem crossing_case (i : Fin 5)
    (hchi : 1 ≤ D (ι i) (ι (i + 2)))
    (hchj : 1 ≤ D (ι (i + 1)) (ι (i + 1 + 2))) : False := by
  have hsymE : ∀ a b, D a b = D b a := by
    intro a b
    have h := congrFun (congrFun hD b) a
    simpa [Matrix.transpose_apply] using h
  have h12 : ∀ j : Fin 5, j + 1 + 2 = j + 3 := by decide
  have h21 : ∀ j : Fin 5, j + 2 + 1 = j + 3 := by decide
  have h31 : ∀ j : Fin 5, j + 3 + 1 = j + 4 := by decide
  have h41 : ∀ j : Fin 5, j + 4 + 1 = j := by decide
  have hne03 : ι i ≠ ι (i + 3) := hι.ne (fin5_ne_add3 i)
  have hex := path_mass_exact M D hq (ι i) (ι (i + 3)) hne03
  -- walk through ι(i+4): weight 4
  have hw1 : D (ι i) (ι (i + 4)) * D (ι (i + 4)) (ι (i + 3)) = 4 := by
    have ha : D (ι i) (ι (i + 4)) = 2 := by
      have hb := hcyc (i + 4)
      rw [h41 i] at hb
      rw [hsymE]
      exact hb
    have hb : D (ι (i + 4)) (ι (i + 3)) = 2 := by
      have hc := hcyc (i + 3)
      rw [h31 i] at hc
      rw [hsymE]
      exact hc
    rw [ha, hb]
    norm_num
  -- walk through ι(i+2): weight ≥ 2 (first chord times cycle edge)
  have hw2 : 2 ≤ D (ι i) (ι (i + 2)) * D (ι (i + 2)) (ι (i + 3)) := by
    have hb : D (ι (i + 2)) (ι (i + 3)) = 2 := by
      have hc := hcyc (i + 2)
      rw [h21 i] at hc
      exact hc
    nlinarith [hchi, hb]
  -- walk through ι(i+1): weight ≥ 2 (cycle edge times second chord)
  have hw3 : 2 ≤ D (ι i) (ι (i + 1)) * D (ι (i + 1)) (ι (i + 3)) := by
    have ha := hcyc i
    have hb : 1 ≤ D (ι (i + 1)) (ι (i + 3)) := by
      rw [← h12 i]
      exact hchj
    nlinarith [hb]
  -- three distinct intermediates
  have hne42 : ι (i + 4) ≠ ι (i + 2) := hι.ne (fin5_add4_ne_add2 i)
  have hne41 : ι (i + 4) ≠ ι (i + 1) := hι.ne (fin5_add4_ne_add1 i)
  have hne21 : ι (i + 2) ≠ ι (i + 1) := hι.ne (fin5_add2_ne_add1 i)
  have hmem : ι (i + 4) ∉ ({ι (i + 2), ι (i + 1)} : Finset (Fin m)) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hne42, hne41]
  have hsub : ∑ y ∈ insert (ι (i + 4))
        ({ι (i + 2), ι (i + 1)} : Finset (Fin m)),
      D (ι i) y * D y (ι (i + 3))
      ≤ ∑ y, D (ι i) y * D y (ι (i + 3)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    exact mul_nonneg (hDnn _ _) (hDnn _ _)
  rw [Finset.sum_insert hmem, Finset.sum_pair hne21, hw1] at hsub
  have hDD : (D * D) (ι i) (ι (i + 3))
      = ∑ y, D (ι i) y * D y (ι (i + 3)) := by
    rw [Matrix.mul_apply]
  have hM : 0 ≤ ∑ p, M p (ι i) * M p (ι (i + 3)) :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (hMnn _ _) (hMnn _ _))
  have hd : 0 ≤ D (ι i) (ι (i + 3)) := hDnn _ _
  rw [hDD] at hex
  linarith

include hq hD hMnn hDnn hι hcyc in
/-- THE C₅ THEOREM: a 5-cycle of the cover carries at most one chord. -/
theorem c5_at_most_one_chord (i j : Fin 5) (hij : i ≠ j)
    (hchi : 1 ≤ D (ι i) (ι (i + 2)))
    (hchj : 1 ≤ D (ι j) (ι (j + 2))) : False := by
  have hcases := fin5_cases i j hij
  rcases hcases with h | h | h | h
  · subst h
    exact crossing_case M D hq hD hMnn hDnn ι hι hcyc i hchi hchj
  · subst h
    exact shared_case M D hq hD hMnn hDnn ι hι hcyc i hchi hchj
  · -- j = i + 3 means i = j + 2: shared with roles swapped
    subst h
    have hi : i = (i + 3) + 2 := fin5_back2 i
    apply shared_case M D hq hD hMnn hDnn ι hι hcyc (i + 3) hchj
    rw [← hi]
    exact hchi
  · -- j = i + 4 means i = j + 1: crossing with roles swapped
    subst h
    have hi : i = (i + 4) + 1 := fin5_back1 i
    apply crossing_case M D hq hD hMnn hDnn ι hι hcyc (i + 4) hchj
    rw [← hi]
    exact hchi

end Cycle

end FloodC5
