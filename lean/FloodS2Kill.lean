/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodS2Kill.lean — the S2 = (5,4,3⁶) design-counting KILL: 92 > 90.

Context (t = 6 quotient of a hypothetical srg(99,14,1,2)): in the S2 shape
the 27 blocks meet the 6 pillars pair-regularly — every unordered pillar
pair {p,q} is covered by exactly 6 blocks, for a total capacity of
C(6,2)·6 = 90 pair-incidences.  The forced cycle structure produces at
least  6·9 (six 3-cycle splits)  +  2·4 (two diagonal splits)  +  30
(the 5-cycle multiplicities)  =  92  pair-incidences.  92 > 90: S2 dead.

MODULE A — integer forcing and the pair minima (omega / interval_cases+decide).
MODULE B — the double-counting identity  Σ_b (m_b² − m_b) = 180 (= 2·90)
           from pair-regularity  Σ_b col_b(p)·col_b(q) = 6  (p ≠ q).
MODULE C — the σ ≤ 1 structural kill at a local-law row: an a-block on a
           pillar excludes two coefficient-≥2 σ-blocks on the same pillar
           (6 − 3·1 − 2·2 = −1 < 0 against a nonnegative sum).

Self-contained: imports Mathlib only.  Zero sorry, zero new axioms.
-/

import Mathlib

namespace FloodS2Kill

/-! ### MODULE A — integer forcing and pair minima -/

/-- Numeric core of the local-law entry kill: with cola_p = 1 and σ_p = 2
the row value 6 − 3·1 − 2·2 = −1 is negative — impossible for a
nonnegative sum. -/
theorem sigma_no_two : (6:ℝ) - 3 * 1 - 2 * 2 < 0 := by norm_num

/-- Scoped scalar form: a nonnegative quantity equal to 6 − 3·ca − 2·σ
with ca = 1 and σ = 2 is a contradiction. -/
theorem sigma_no_two_forcing (np ca sig : ℝ) (hn : 0 ≤ np)
    (heq : np = 6 - 3 * ca - 2 * sig) (hca : ca = 1) (hsig : sig = 2) :
    False := by
  rw [heq, hca, hsig] at hn
  norm_num at hn

/-- Divisibility forcing at p = 0 rows: 6t + r = 12 with 0 ≤ r ≤ 5 forces
t = 2, r = 0. -/
theorem s2_forcing_p0 (t r : ℤ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hr5 : r ≤ 5)
    (h : 6 * t + r = 12) : t = 2 ∧ r = 0 := by omega

/-- Divisibility forcing at σ = 1 rows: 6t + r = 10 with 0 ≤ r ≤ 5 forces
t = 1, r = 4. -/
theorem s2_forcing_sig1 (t r : ℤ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hr5 : r ≤ 5)
    (h : 6 * t + r = 10) : t = 1 ∧ r = 4 := by omega

/-- 3-cycle pair minimum: a 5/2-split parameter s ≤ 5 forces at least
C(s+1,2) + C(5−s+1,2) ≥ 9 repeated pillar pairs. -/
theorem pair_min_3cycle (s : ℕ) (hs : s ≤ 5) :
    9 ≤ Nat.choose (s + 1) 2 + Nat.choose (5 - s + 1) 2 := by
  interval_cases s <;> decide

/-- Diagonal pair minimum: a split parameter a ≤ 5 forces at least
C(a,2) + C(5−a,2) ≥ 4 repeated pillar pairs. -/
theorem pair_min_diag (a : ℕ) (ha : a ≤ 5) :
    4 ≤ Nat.choose a 2 + Nat.choose (5 - a) 2 := by
  interval_cases a <;> decide

/-- Linear lower bound for the choose function on 0..5 (ℕ-shifted form):
4k ≤ C(k,2) + 10, tight at k = 4 and k = 5. -/
theorem choose_linear_lb (k : ℕ) (hk : k ≤ 5) :
    4 * k ≤ Nat.choose k 2 + 10 := by
  interval_cases k <;> decide

/-- 5-cycle pair minimum: five multiplicities ≤ 5 summing to 20 force at
least Σ C(mᵢ,2) ≥ 30 repeated pillar pairs (convexity, via the linear
lower bound C(m,2) ≥ 4m − 10 on 0..5). -/
theorem pair_min_5cycle (m : Fin 5 → ℕ) (hm : ∀ i, m i ≤ 5)
    (hsum : Finset.univ.sum m = 20) :
    30 ≤ Finset.univ.sum (fun i => Nat.choose (m i) 2) := by
  have h1 : Finset.univ.sum (fun i => 4 * m i)
      ≤ Finset.univ.sum (fun i => Nat.choose (m i) 2 + 10) :=
    Finset.sum_le_sum (fun i _ => choose_linear_lb (m i) (hm i))
  have hL : Finset.univ.sum (fun i => 4 * m i) = 4 * Finset.univ.sum m := by
    rw [Finset.mul_sum]
  have hR : Finset.univ.sum (fun i => Nat.choose (m i) 2 + 10)
      = Finset.univ.sum (fun i => Nat.choose (m i) 2) + 50 := by
    have h50 : Finset.univ.sum (fun _ : Fin 5 => 10) = 50 := by simp
    rw [Finset.sum_add_distrib, h50]
  rw [hL, hR, hsum] at h1
  omega

/-- The design capacity: C(6,2)·6 = 90 pair-incidences. -/
theorem s2_design_capacity : Nat.choose 6 2 * 6 = 90 := by decide

/-- The dead count: 6·9 + 8 + 30 = 92, and 92 exceeds the design capacity
90 = C(6,2)·6. -/
theorem s2_count_dead : 6 * 9 + 8 + 30 = 92 ∧ 92 > Nat.choose 6 2 * 6 := by
  refine ⟨by norm_num, by decide⟩

/-- Abstract form of the kill: one and the same pair-incidence total cannot
be ≤ 90 (design capacity) and ≥ 92 (forced by the pair minima). -/
theorem s2_kill (total : ℕ) (h_upper : total ≤ Nat.choose 6 2 * 6)
    (h_lower : 92 ≤ total) : False := by
  have hcap : Nat.choose 6 2 * 6 = 90 := by decide
  omega

/-- Summed form of the kill: six counts ≥ 9, two counts ≥ 4, one count
≥ 30 cannot fit inside the capacity C(6,2)·6 = 90. -/
theorem s2_contradiction
    (c3 : Fin 6 → ℕ) (hc3 : ∀ j, 9 ≤ c3 j)
    (cd : Fin 2 → ℕ) (hcd : ∀ j, 4 ≤ cd j)
    (c5 : ℕ) (hc5 : 30 ≤ c5)
    (htotal : Finset.univ.sum c3 + Finset.univ.sum cd + c5
      ≤ Nat.choose 6 2 * 6) : False := by
  have h3 : 54 ≤ Finset.univ.sum c3 := by
    have h : Finset.univ.sum (fun _ : Fin 6 => 9) ≤ Finset.univ.sum c3 :=
      Finset.sum_le_sum (fun j _ => hc3 j)
    have hc : Finset.univ.sum (fun _ : Fin 6 => 9) = 54 := by simp
    omega
  have hd : 8 ≤ Finset.univ.sum cd := by
    have h : Finset.univ.sum (fun _ : Fin 2 => 4) ≤ Finset.univ.sum cd :=
      Finset.sum_le_sum (fun j _ => hcd j)
    have hc : Finset.univ.sum (fun _ : Fin 2 => 4) = 8 := by simp
    omega
  have hcap : Nat.choose 6 2 * 6 = 90 := by decide
  omega

/-- THE COMPOSED S2 KILL, 92 > 90.  Any S2 configuration — six 3-cycle
split parameters s_j ≤ 5, two diagonal parameters a_j ≤ 5, five 5-cycle
multiplicities mᵢ ≤ 5 summing to 20 — forces a pair-incidence total of at
least 6·9 + 2·4 + 30 = 92, which cannot fit inside the pair-regular design
capacity C(6,2)·6 = 90.  S2 = (5,4,3⁶) is dead. -/
theorem s2_dead
    (s : Fin 6 → ℕ) (hs : ∀ j, s j ≤ 5)
    (a : Fin 2 → ℕ) (ha : ∀ j, a j ≤ 5)
    (m : Fin 5 → ℕ) (hm : ∀ i, m i ≤ 5)
    (hmsum : Finset.univ.sum m = 20)
    (htotal :
      (Finset.univ.sum (fun j =>
        Nat.choose (s j + 1) 2 + Nat.choose (5 - s j + 1) 2))
      + (Finset.univ.sum (fun j =>
          Nat.choose (a j) 2 + Nat.choose (5 - a j) 2))
      + (Finset.univ.sum (fun i => Nat.choose (m i) 2))
      ≤ Nat.choose 6 2 * 6) : False :=
  s2_contradiction
    (fun j => Nat.choose (s j + 1) 2 + Nat.choose (5 - s j + 1) 2)
    (fun j => pair_min_3cycle (s j) (hs j))
    (fun j => Nat.choose (a j) 2 + Nat.choose (5 - a j) 2)
    (fun j => pair_min_diag (a j) (ha j))
    (Finset.univ.sum (fun i => Nat.choose (m i) 2))
    (pair_min_5cycle m hm hmsum)
    htotal

/-! ### MODULE B — the double-counting identity Σ_b (m_b² − m_b) = 180 -/

/-- DOUBLE COUNTING.  For a 0/1 block-pillar incidence family
col : Fin 27 → Fin 6 → ℝ that is pair-regular — every ordered pair of
distinct pillars is covered by exactly 6 blocks — the block masses
m_b = Σ_p col b p satisfy  Σ_b (m_b² − m_b) = 30·6 = 180  (the doubled
form of Σ_b C(m_b,2) = 90, stated division-free over ℝ). -/
theorem sum_msq_sub_m
    (col : Fin 27 → Fin 6 → ℝ)
    (h01 : ∀ b p, col b p = 0 ∨ col b p = 1)
    (hpair : ∀ p q : Fin 6, p ≠ q →
      (Finset.univ.sum (fun b => col b p * col b q)) = 6) :
    (Finset.univ.sum (fun b =>
      (Finset.univ.sum (fun p => col b p)) ^ 2
        - Finset.univ.sum (fun p => col b p))) = 180 := by
  have hidem : ∀ b p, col b p * col b p = col b p := by
    intro b p
    rcases h01 b p with h | h <;> rw [h] <;> ring
  -- per-block: m_b² − m_b = the off-diagonal double sum
  have hb : ∀ b : Fin 27,
      (Finset.univ.sum (fun p => col b p)) ^ 2
        - Finset.univ.sum (fun p => col b p)
      = Finset.univ.sum (fun p =>
          Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q)) := by
    intro b
    have hsq : (Finset.univ.sum (fun p => col b p)) ^ 2
        = Finset.univ.sum (fun p =>
            Finset.univ.sum (fun q => col b p * col b q)) := by
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by rw [Finset.mul_sum])
    have hsplit : ∀ p : Fin 6,
        Finset.univ.sum (fun q => col b p * col b q)
        = col b p
          + Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q) := by
      intro p
      have h : (Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q))
          + col b p * col b p
          = Finset.univ.sum (fun q => col b p * col b q) :=
        Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p)
      rw [hidem b p] at h
      linarith
    rw [hsq, Finset.sum_congr rfl (fun p _ => hsplit p),
        Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl (fun b _ => hb b)]
  -- swap Σ_b and Σ_p
  have step1 : (Finset.univ.sum (fun b : Fin 27 =>
      Finset.univ.sum (fun p : Fin 6 =>
        Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q))))
      = Finset.univ.sum (fun p : Fin 6 =>
          Finset.univ.sum (fun b : Fin 27 =>
            Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q))) :=
    Finset.sum_comm
  rw [step1]
  -- swap Σ_b and Σ_q (the erase set is constant in b)
  have step2 : ∀ p : Fin 6,
      Finset.univ.sum (fun b : Fin 27 =>
        Finset.sum (Finset.univ.erase p) (fun q => col b p * col b q))
      = Finset.sum (Finset.univ.erase p) (fun q =>
          Finset.univ.sum (fun b : Fin 27 => col b p * col b q)) :=
    fun p => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun p _ => step2 p)]
  -- pair-regularity: each inner block sum is 6
  have step3 : ∀ p : Fin 6,
      Finset.sum (Finset.univ.erase p) (fun q =>
        Finset.univ.sum (fun b : Fin 27 => col b p * col b q))
      = Finset.sum (Finset.univ.erase p) (fun _ => (6:ℝ)) :=
    fun p => Finset.sum_congr rfl
      (fun q hq => hpair p q (Finset.ne_of_mem_erase hq).symm)
  rw [Finset.sum_congr rfl (fun p _ => step3 p)]
  -- Σ_p Σ_{q ≠ p} 6 = 6 · 5 · 6 = 180
  have hcard : ∀ p : Fin 6, (Finset.univ.erase p).card = 5 := by
    intro p
    simp [Finset.card_erase_of_mem]
  have hconst : ∀ p : Fin 6,
      Finset.sum (Finset.univ.erase p) (fun _ => (6:ℝ)) = 30 := by
    intro p
    rw [Finset.sum_const, hcard p, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl (fun p _ => hconst p), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### MODULE C — the structural σ-kill at a local-law row -/

/-- Vector-level σ-kill, sum form: a family of 27 nonnegative row
contributions summing to 6 − 3·ca − 2·σ with ca = 1, σ = 2 is a
contradiction (the sum would equal −1). -/
theorem sigma_no_two_vector (f : Fin 27 → ℝ) (hnn : ∀ w, 0 ≤ f w)
    (ca sig : ℝ) (hca : ca = 1) (hsig : sig = 2)
    (hsum : Finset.univ.sum f = 6 - 3 * ca - 2 * sig) : False := by
  have h0 : (0:ℝ) ≤ Finset.univ.sum f :=
    Finset.sum_nonneg (fun w _ => hnn w)
  rw [hsum, hca, hsig] at h0
  norm_num at h0

/-- STRUCTURAL σ ≤ 1.  Local-law row at an a-block ba and pillar p:
Σ_w dcoef w · col w p = 6 − 3·col ba p, with nonnegative D-coefficients
and 0/1 incidences.  If the a-block itself uses pillar p (col ba p = 1),
then any set S of σ-blocks with D-coefficient ≥ 2 all using pillar p has
|S| ≤ 1: two of them would contribute ≥ 4 to a row worth only 3. -/
theorem sigma_le_one
    (col : Fin 27 → Fin 6 → ℝ) (dcoef : Fin 27 → ℝ) (ba : Fin 27) (p : Fin 6)
    (hd_nn : ∀ w, 0 ≤ dcoef w)
    (h01 : ∀ w, col w p = 0 ∨ col w p = 1)
    (hlaw : (Finset.univ.sum (fun w => dcoef w * col w p))
      = 6 - 3 * col ba p)
    (hba : col ba p = 1)
    (S : Finset (Fin 27))
    (hcoef : ∀ w ∈ S, 2 ≤ dcoef w)
    (hcol : ∀ w ∈ S, col w p = 1) :
    S.card ≤ 1 := by
  have hterm_nn : ∀ w : Fin 27, 0 ≤ dcoef w * col w p := by
    intro w
    rcases h01 w with h | h
    · rw [h, mul_zero]
    · rw [h, mul_one]; exact hd_nn w
  have hsub : Finset.sum S (fun w => dcoef w * col w p)
      ≤ Finset.univ.sum (fun w => dcoef w * col w p) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun w _ _ => hterm_nn w)
  have hSlb : (2:ℝ) * S.card
      ≤ Finset.sum S (fun w => dcoef w * col w p) := by
    have h2 : ∀ w ∈ S, (2:ℝ) ≤ dcoef w * col w p := by
      intro w hw
      rw [hcol w hw, mul_one]
      exact hcoef w hw
    have h := Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul] at h
    linarith
  rw [hlaw, hba] at hsub
  norm_num at hsub
  by_contra hgt
  rw [not_le] at hgt
  have h2c : 2 ≤ S.card := hgt
  have h2cr : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2c
  linarith

/-- THE STRUCTURAL σ-KILL.  Same setting as `sigma_le_one`: two distinct
σ-blocks with D-coefficient ≥ 2 on a pillar used by the a-block contradict
the local-law row — the vector-level form of 6 − 3·1 − 2·2 < 0. -/
theorem sigma_kill_structural
    (col : Fin 27 → Fin 6 → ℝ) (dcoef : Fin 27 → ℝ) (ba : Fin 27) (p : Fin 6)
    (hd_nn : ∀ w, 0 ≤ dcoef w)
    (h01 : ∀ w, col w p = 0 ∨ col w p = 1)
    (hlaw : (Finset.univ.sum (fun w => dcoef w * col w p))
      = 6 - 3 * col ba p)
    (hba : col ba p = 1)
    (S : Finset (Fin 27)) (hcard : S.card = 2)
    (hcoef : ∀ w ∈ S, 2 ≤ dcoef w)
    (hcol : ∀ w ∈ S, col w p = 1) : False := by
  have h := sigma_le_one col dcoef ba p hd_nn h01 hlaw hba S hcoef hcol
  omega

end FloodS2Kill
