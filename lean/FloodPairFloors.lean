/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodPairFloors.lean — the PAIR-COUNT FLOOR machinery of Round 9
(flood-spectrum.tex, Theorem floors), kernel-verified.

Content:
  * pattern_floor — inclusion–exclusion: two 0/1 patterns on ℤ/ℓ with
    counts c, c' overlap in ≥ c + c' − ℓ positions
  * one_cycle_overflow — a single cycle on which every point attains count c
    with 2c − ℓ > 6 contradicts the exact pair count 6
  * two_cycle_overflow — two disjoint cycles with per-point counts c₁, c₂ and
    (2c₁ − ℓ₁) + (2c₂ − ℓ₂) > 6 likewise
  * floor_21 / floor_24 / floor_27 — the cap-value arithmetic
    2⌊2ℓ/3⌋ − ℓ = 7, 8, 9 for ℓ = 21, 24, 27 (so a cap-attaining cycle
    of those lengths is excluded by one_cycle_overflow alone)
  * floor_pair_14_11 — sample pair exclusion: 4 + 3 = 7 > 6

Hypotheses are block11's output (pair count exactly 6) plus 0/1 entries;
the pattern plumbing mirrors FloodNo3Rigidity.twelve_cycle_bomb.
No sorry, standard axioms only.
-/

import Mathlib

open Matrix Finset

namespace FloodPairFloors

/-- All-ones matrix. -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- Number of true positions. -/
def cnt {l : ℕ} (f : Fin l → Bool) : ℕ := ∑ i, if f i then 1 else 0

/-- Number of common true positions. -/
def cnt2 {l : ℕ} (f g : Fin l → Bool) : ℕ :=
  ∑ i, if f i && g i then 1 else 0

/-- Inclusion–exclusion floor: overlap ≥ c + c' − ℓ (over ℤ). -/
theorem pattern_floor {l : ℕ} (f g : Fin l → Bool) :
    (cnt f : ℤ) + (cnt g : ℤ) - l ≤ (cnt2 f g : ℤ) := by
  have hpt : ∀ i : Fin l,
      (if f i then (1 : ℤ) else 0) + (if g i then (1 : ℤ) else 0) - 1
        ≤ (if f i && g i then (1 : ℤ) else 0) := by
    intro i
    cases hf : f i <;> cases hg : g i <;> simp
  have hsum : ∑ i : Fin l,
      ((if f i then (1 : ℤ) else 0) + (if g i then (1 : ℤ) else 0) - 1)
      ≤ ∑ i : Fin l, (if f i && g i then (1 : ℤ) else 0) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hL : ∑ i : Fin l,
      ((if f i then (1 : ℤ) else 0) + (if g i then (1 : ℤ) else 0) - 1)
      = (cnt f : ℤ) + (cnt g : ℤ) - l := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hf : ∑ i : Fin l, (if f i then (1 : ℤ) else 0) = (cnt f : ℤ) := by
      rw [cnt]
      push_cast
      exact Finset.sum_congr rfl (fun i _ => by cases f i <;> simp)
    have hg : ∑ i : Fin l, (if g i then (1 : ℤ) else 0) = (cnt g : ℤ) := by
      rw [cnt]
      push_cast
      exact Finset.sum_congr rfl (fun i _ => by cases g i <;> simp)
    rw [hf, hg]
  have hR : ∑ i : Fin l, (if f i && g i then (1 : ℤ) else 0)
      = (cnt2 f g : ℤ) := by
    rw [cnt2]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => by cases (f i && g i) <;> simp)
  rw [hL, hR] at hsum
  exact hsum

section Overflow

variable {m : ℕ} (M : Matrix (Fin 6) (Fin m) ℝ)
  (hMM : ∀ p q : Fin 6, p ≠ q → ∑ b, M p b * M q b = 6)
  (hM01 : ∀ p b, M p b = 0 ∨ M p b = 1)

/-- Bridge: the cycle-restricted co-occurrence sum equals the pattern
overlap count. -/
theorem image_sum_eq_cnt2 {l : ℕ} (ι : Fin l → Fin m)
    (pat : Fin 6 → Fin l → Bool)
    (hpat : ∀ p a, pat p a = true ↔ M p (ι a) = 1)
    (hM01' : ∀ p b, M p b = 0 ∨ M p b = 1)
    (p q : Fin 6) :
    ∑ a : Fin l, M p (ι a) * M q (ι a)
      = (cnt2 (pat p) (pat q) : ℝ) := by
  have hval : ∀ (x : Fin 6) (a : Fin l),
      M x (ι a) = (if pat x a then (1 : ℝ) else 0) := by
    intro x a
    cases hpx : pat x a
    · rcases hM01' x (ι a) with h0 | h1
      · rw [h0]; simp
      · have h2 := (hpat x a).mpr h1
        rw [h2] at hpx
        simp at hpx
    · rw [(hpat x a).mp hpx]; simp
  calc ∑ a : Fin l, M p (ι a) * M q (ι a)
      = ∑ a : Fin l, (if pat p a && pat q a then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hval p a, hval q a]
        cases pat p a <;> cases pat q a <;> simp
    _ = (cnt2 (pat p) (pat q) : ℝ) := by
        rw [cnt2]
        push_cast
        exact Finset.sum_congr rfl (fun a _ => by
          cases (pat p a && pat q a) <;> simp)

include hM01 in
/-- Restriction bound: any image-restricted co-occurrence sum is at most
the full pair count. -/
theorem image_sum_le {l : ℕ} (ι : Fin l → Fin m)
    (hι : Function.Injective ι) (p q : Fin 6) :
    ∑ a : Fin l, M p (ι a) * M q (ι a) ≤ ∑ b, M p b * M q b := by
  have himg : ∑ b ∈ Finset.univ.image ι, M p b * M q b
      = ∑ a : Fin l, M p (ι a) * M q (ι a) :=
    Finset.sum_image (fun x _ y _ h => hι h)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro b _ _
  rcases hM01 p b with h0 | h1
  · rw [h0]; simp
  · rcases hM01 q b with g0 | g1
    · rw [g0]; simp
    · rw [h1, g1]; norm_num

include hMM hM01 in
/-- ONE-CYCLE OVERFLOW: a cycle on which two points both have pattern count
c with 2c − ℓ > 6 contradicts the exact pair count. -/
theorem one_cycle_overflow {l : ℕ} (ι : Fin l → Fin m)
    (hι : Function.Injective ι)
    (pat : Fin 6 → Fin l → Bool)
    (hpat : ∀ p a, pat p a = true ↔ M p (ι a) = 1)
    (c : ℕ) (hc : ∀ p, cnt (pat p) = c)
    (hover : 6 < 2 * (c : ℤ) - l) : False := by
  have hpq : (0 : Fin 6) ≠ 1 := by decide
  have hfloor := pattern_floor (pat 0) (pat 1)
  rw [hc 0, hc 1] at hfloor
  have hsum := image_sum_eq_cnt2 M ι pat hpat hM01 0 1
  have hle := image_sum_le M hM01 ι hι 0 1
  rw [hMM 0 1 hpq, hsum] at hle
  -- (cnt2 : ℝ) ≤ 6 but cnt2 ≥ 2c − ℓ > 6
  have hZ : (cnt2 (pat 0) (pat 1) : ℤ) ≤ 6 := by
    exact_mod_cast hle
  omega

include hMM hM01 in
/-- TWO-CYCLE OVERFLOW: two disjoint cycles with per-point counts c₁, c₂ and
(2c₁ − ℓ₁) + (2c₂ − ℓ₂) > 6 contradict the exact pair count. -/
theorem two_cycle_overflow {l1 l2 : ℕ}
    (ι1 : Fin l1 → Fin m) (ι2 : Fin l2 → Fin m)
    (hι1 : Function.Injective ι1) (hι2 : Function.Injective ι2)
    (hdisj : ∀ a b, ι1 a ≠ ι2 b)
    (pat1 : Fin 6 → Fin l1 → Bool) (pat2 : Fin 6 → Fin l2 → Bool)
    (hpat1 : ∀ p a, pat1 p a = true ↔ M p (ι1 a) = 1)
    (hpat2 : ∀ p a, pat2 p a = true ↔ M p (ι2 a) = 1)
    (c1 c2 : ℕ)
    (hc1 : ∀ p, cnt (pat1 p) = c1) (hc2 : ∀ p, cnt (pat2 p) = c2)
    (hover : 6 < (2 * (c1 : ℤ) - l1) + (2 * (c2 : ℤ) - l2)) : False := by
  have hpq : (0 : Fin 6) ≠ 1 := by decide
  have hf1 := pattern_floor (pat1 0) (pat1 1)
  rw [hc1 0, hc1 1] at hf1
  have hf2 := pattern_floor (pat2 0) (pat2 1)
  rw [hc2 0, hc2 1] at hf2
  have hs1 := image_sum_eq_cnt2 M ι1 pat1 hpat1 hM01 0 1
  have hs2 := image_sum_eq_cnt2 M ι2 pat2 hpat2 hM01 0 1
  -- the union of the two disjoint images is still ≤ the total
  have hdisjF : Disjoint (Finset.univ.image ι1) (Finset.univ.image ι2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    exact hdisj a b (ha.trans hb.symm)
  have himg1 : ∑ b ∈ Finset.univ.image ι1, M 0 b * M 1 b
      = ∑ a : Fin l1, M 0 (ι1 a) * M 1 (ι1 a) :=
    Finset.sum_image (fun x _ y _ h => hι1 h)
  have himg2 : ∑ b ∈ Finset.univ.image ι2, M 0 b * M 1 b
      = ∑ a : Fin l2, M 0 (ι2 a) * M 1 (ι2 a) :=
    Finset.sum_image (fun x _ y _ h => hι2 h)
  have hunion : ∑ b ∈ Finset.univ.image ι1 ∪ Finset.univ.image ι2,
      M 0 b * M 1 b ≤ ∑ b, M 0 b * M 1 b := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    rcases hM01 0 b with h0 | h1
    · rw [h0]; simp
    · rcases hM01 1 b with g0 | g1
      · rw [g0]; simp
      · rw [h1, g1]; norm_num
  rw [Finset.sum_union hdisjF, himg1, himg2, hs1, hs2,
      hMM 0 1 hpq] at hunion
  have hZ : (cnt2 (pat1 0) (pat1 1) : ℤ)
      + (cnt2 (pat2 0) (pat2 1) : ℤ) ≤ 6 := by
    exact_mod_cast hunion
  omega

end Overflow

/-! ### Cap-value arithmetic: the single-cycle exclusions -/

theorem floor_21 : 2 * (2 * 21 / 3 : ℤ) - 21 = 7 := by norm_num
theorem floor_24 : 2 * (2 * 24 / 3 : ℤ) - 24 = 8 := by norm_num
theorem floor_27 : 2 * (2 * 27 / 3 : ℤ) - 27 = 9 := by norm_num

/-- Sample pair exclusion: cap-attaining 14- and 11-cycles cannot
coexist (floors 4 + 3 = 7 > 6). -/
theorem floor_pair_14_11 :
    6 < (2 * ((2 * 14 / 3 : ℕ) : ℤ) - 14)
      + (2 * ((2 * 11 / 3 : ℕ) : ℤ) - 11) := by norm_num

end FloodPairFloors
