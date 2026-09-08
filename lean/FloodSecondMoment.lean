/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodSecondMoment.lean — the SECOND-MOMENT SQUEEZE and the rigidity layer of
the flood (flood-spectrum.tex, Round 7: Lemma sq, the pinning step of Lemma
rigid, and the budget arithmetic of Theorem exec).

Content (all over ℤ, no axioms, no sorry):
  * sum_center_expand — ∑(mᵢ−c)² = ∑mᵢ² − 2c∑mᵢ + bc²
  * cs_ones           — (∑m)² ≤ b·∑m²  (Cauchy–Schwarz against 𝟙)
  * sum_sq_parity     — ∑m² ≡ ∑m (mod 2)   (m(m−1) is even)
  * sum_sq_total      — ∑m = 72 and ∑m(m−1) = 180 (= ∑C(m,2) = 90) give
                        ∑m² = 252: the design's fixed second moment
  * minsq_*           — the per-cycle minima used in the survivor kills:
                        (μ over b blocks) ↦ min ∑m²:
                        (48,12)→192, (24,6)→96, (22,6)→82, (18,6)→54,
                        (18,5)→66, (10,4)→26, (4,3)→6, (2,3)→2, (1,3)→1
                        (each = CS floor + the parity bump)
  * forced_equal      — equality rigidity: ∑m = bc, ∑m² = bc² ⟹ m ≡ c
                        (the all-4s / all-3s block-size forcing)
  * pinned_at_cap     — τ ≤ cap with ∑τ = b·cap ⟹ τ ≡ cap (cap-pinning)
  * mu_cap            — ∑τ ≤ b·cap (the μ-cap of Lemma no3)
  * alternation_parity— vanishing alternating sum of a 0/1 vector ⟹ even
                        total (the per-point parity law P1 of the strike)
  * kill_* / rigid_forcing_* — the budget arithmetic of Theorem exec:
                        254 > 252, 256 > 252, and the equality forcings

Paper → Lean map: Lemma sq = sum_sq_total + minsq_* + forced_equal;
Theorem exec (ii) = kill_6_5_5_4_4_3; exec (i)'s overflow profile and exec
(iii)'s two overflow profiles = kill_12_6_3_3_3_P1 / kill_666_C1 / kill_666_C2;
the equality profiles = rigid_forcing_* + forced_equal (then the residue bomb
and the prism argument, FloodNo3Rigidity.lean / FloodPrism.lean, finish).
-/

import Mathlib

namespace FloodSecondMoment

/-- Center expansion: ∑(mᵢ − c)² = ∑mᵢ² − 2c·∑mᵢ + b·c². -/
theorem sum_center_expand {b : ℕ} (m : Fin b → ℤ) (c : ℤ) :
    ∑ i, (m i - c)^2
      = (∑ i, (m i)^2) - 2*c*(∑ i, m i) + (b : ℤ)*c^2 := by
  calc ∑ i, (m i - c)^2
      = ∑ i, ((m i)^2 - 2*c*(m i) + c^2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i, ((m i)^2 - 2*c*(m i))) + ∑ _i : Fin b, c^2 :=
        Finset.sum_add_distrib
    _ = ((∑ i, (m i)^2) - ∑ i, 2*c*(m i)) + ∑ _i : Fin b, c^2 := by
        rw [Finset.sum_sub_distrib]
    _ = (∑ i, (m i)^2) - 2*c*(∑ i, m i) + (b : ℤ)*c^2 := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]

/-- Cauchy–Schwarz against 𝟙: (∑m)² ≤ b·∑m². -/
theorem cs_ones {b : ℕ} (m : Fin b → ℤ) :
    (∑ i, m i)^2 ≤ (b : ℤ) * ∑ i, (m i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin b))
    (fun _ => (1:ℤ)) m
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

/-- Parity: ∑m² ≡ ∑m (mod 2), because m(m−1) is always even. -/
theorem sum_sq_parity {b : ℕ} (m : Fin b → ℤ) :
    Even ((∑ i, (m i)^2) - ∑ i, m i) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ Even (fun a b ha hb => ha.add hb)
    ⟨0, by ring⟩ ?_
  intro i _
  have h : (m i)^2 - m i = m i * (m i - 1) := by ring
  rw [h]
  rcases Int.even_or_odd (m i) with he | ho
  · exact he.mul_right _
  · have he' : Even (m i - 1) := by
      obtain ⟨t, ht⟩ := ho
      exact ⟨t, by omega⟩
    exact he'.mul_left _

/-- The design's fixed second moment: ∑m = 72 and ∑m(m−1) = 180
(i.e. ∑C(m,2) = 90) give ∑m² = 252. -/
theorem sum_sq_total {N : ℕ} (m : Fin N → ℤ)
    (h1 : ∑ i, m i = 72) (h2 : ∑ i, m i * (m i - 1) = 180) :
    ∑ i, (m i)^2 = 252 := by
  have h3 : ∑ i, (m i)^2 = ∑ i, (m i * (m i - 1) + m i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [h3, Finset.sum_add_distrib, h1, h2]
  norm_num

/-! ### The per-cycle minima (CS floor + parity bump), instance by instance.
Only the sum constraint is needed for the lower bound — the size caps
0 ≤ m ≤ 6 matter for attainability, not for the bound. -/

/-- μ = 48 over 12 blocks: ∑m² ≥ 192 (equal split 4¹²). -/
theorem minsq_48_12 (m : Fin 12 → ℤ) (h : ∑ i, m i = 48) :
    192 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 24 over 6 blocks: ∑m² ≥ 96 (equal split 4⁶). -/
theorem minsq_24_6 (m : Fin 6 → ℤ) (h : ∑ i, m i = 24) :
    96 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 22 over 6 blocks: ∑m² ≥ 82 (CS floor 81, parity bumps to 82). -/
theorem minsq_22_6 (m : Fin 6 → ℤ) (h : ∑ i, m i = 22) :
    82 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 18 over 6 blocks: ∑m² ≥ 54 (equal split 3⁶). -/
theorem minsq_18_6 (m : Fin 6 → ℤ) (h : ∑ i, m i = 18) :
    54 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 18 over 5 blocks: ∑m² ≥ 66 (CS floor 65, parity bumps to 66). -/
theorem minsq_18_5 (m : Fin 5 → ℤ) (h : ∑ i, m i = 18) :
    66 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 10 over 4 blocks: ∑m² ≥ 26 (CS floor 25, parity bumps to 26). -/
theorem minsq_10_4 (m : Fin 4 → ℤ) (h : ∑ i, m i = 10) :
    26 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 4 over 3 blocks: ∑m² ≥ 6 (CS floor 6 = 2² + 1 + 1). -/
theorem minsq_4_3 (m : Fin 3 → ℤ) (h : ∑ i, m i = 4) :
    6 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 2 over 3 blocks: ∑m² ≥ 2. -/
theorem minsq_2_3 (m : Fin 3 → ℤ) (h : ∑ i, m i = 2) :
    2 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-- μ = 1 over 3 blocks: ∑m² ≥ 1. -/
theorem minsq_1_3 (m : Fin 3 → ℤ) (h : ∑ i, m i = 1) :
    1 ≤ ∑ i, (m i)^2 := by
  have hcs := cs_ones m
  have hp := sum_sq_parity m
  rw [h] at hcs hp
  rw [Int.even_iff] at hp
  norm_num at hcs
  omega

/-! ### Rigidity: the equality cases -/

/-- Equality rigidity: ∑m = b·c and ∑m² = b·c² force every mᵢ = c
(∑(mᵢ−c)² = 0 and squares are nonnegative). -/
theorem forced_equal {b : ℕ} (c : ℤ) (m : Fin b → ℤ)
    (hs : ∑ i, m i = (b : ℤ) * c) (hq : ∑ i, (m i)^2 = (b : ℤ) * c^2) :
    ∀ i, m i = c := by
  have hz : ∑ i, (m i - c)^2 = 0 := by
    rw [sum_center_expand, hs, hq]; ring
  intro i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (m j - c))).mp hz i (Finset.mem_univ i)
  have h2 : m i - c = 0 := by
    exact sq_eq_zero_iff.mp h
  omega

/-- The cap-pinned 12-cycle at equality: all twelve block sizes are 4. -/
theorem rigid_all_fours_12 (m : Fin 12 → ℤ) (hs : ∑ i, m i = 48)
    (hq : ∑ i, (m i)^2 = 192) : ∀ i, m i = 4 :=
  forced_equal 4 m (by rw [hs]; norm_num) (by rw [hq]; norm_num)

/-- The cap-pinned chordless 6-cycle at equality: all six block sizes are 4. -/
theorem rigid_all_fours_6 (m : Fin 6 → ℤ) (hs : ∑ i, m i = 24)
    (hq : ∑ i, (m i)^2 = 96) : ∀ i, m i = 4 :=
  forced_equal 4 m (by rw [hs]; norm_num) (by rw [hq]; norm_num)

/-- The forced third 6-cycle at equality: all six block sizes are 3
(the prism argument's six size-3 blocks). -/
theorem rigid_all_threes_6 (m : Fin 6 → ℤ) (hs : ∑ i, m i = 18)
    (hq : ∑ i, (m i)^2 = 54) : ∀ i, m i = 3 :=
  forced_equal 3 m (by rw [hs]; norm_num) (by rw [hq]; norm_num)

/-- Linear pinch (cap-pinning): τ ≤ cap everywhere with ∑τ = b·cap forces
every τᵢ = cap.  With cap = ⌊2ℓ/3⌋ this is the "every point attains the
no-3-consecutive cap" step of Lemma rigid. -/
theorem pinned_at_cap {b : ℕ} (cap : ℤ) (t : Fin b → ℤ)
    (hle : ∀ i, t i ≤ cap) (hsum : ∑ i, t i = (b : ℤ) * cap) :
    ∀ i, t i = cap := by
  have hz : ∑ i, (cap - t i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  intro i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by have := hle j; omega)).mp hz i (Finset.mem_univ i)
  omega

/-- μ-cap: entrywise τ ≤ cap gives ∑τ ≤ b·cap (μ_C ≤ 6⌊2ℓ/3⌋ with b = 6
points and cap = ⌊2ℓ/3⌋ from FloodNo3Rigidity). -/
theorem mu_cap {b : ℕ} (cap : ℤ) (t : Fin b → ℤ) (hle : ∀ i, t i ≤ cap) :
    ∑ i, t i ≤ (b : ℤ) * cap := by
  calc ∑ i, t i ≤ ∑ _i : Fin b, cap := Finset.sum_le_sum (fun i _ => hle i)
    _ = (b : ℤ) * cap := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Alternation parity (the strike's law P1, per point): a 0/1 vector whose
alternating ±1 sum vanishes has even total sum.  The vanishing is supplied
upstream by M·z_C = 0 on chordless even cycles (alternation_forcing /
lemma7_from_quotient, FloodBridges.lean). -/
theorem alternation_parity {b : ℕ} (v : Fin b → ℤ)
    (halt : ∑ i : Fin b, (-1 : ℤ)^(i.val) * v i = 0) :
    Even (∑ i, v i) := by
  have hsplit : ∑ i, v i
      = (∑ i : Fin b, (-1 : ℤ)^(i.val) * v i)
        + ∑ i : Fin b, (1 - (-1 : ℤ)^(i.val)) * v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit, halt, zero_add]
  refine Finset.sum_induction _ Even (fun a b ha hb => ha.add hb)
    ⟨0, by ring⟩ ?_
  intro i _
  rcases Nat.even_or_odd i.val with he | ho
  · rw [he.neg_one_pow]
    exact ⟨0, by ring⟩
  · rw [ho.neg_one_pow]
    exact ⟨v i, by ring⟩

/-! ### The budget arithmetic of Theorem exec.  Each `sᵢ` is a cycle's
∑m² contribution; the hypotheses are the minsq_* bounds; the total is the
design's fixed 252 (sum_sq_total). -/

/-- Exec (ii): the (6,5,5,4,4,3) survivor stacks 96+66+66+26+0+2 = 256 > 252.
Dead. -/
theorem kill_6_5_5_4_4_3 (s1 s2 s3 s4 s5 s6 : ℤ)
    (h1 : 96 ≤ s1) (h2 : 66 ≤ s2) (h3 : 66 ≤ s3) (h4 : 26 ≤ s4)
    (h5 : 0 ≤ s5) (h6 : 2 ≤ s6)
    (htot : s1 + s2 + s3 + s4 + s5 + s6 = 252) : False := by omega

/-- Exec (i), overflow profile of type (12,6,3,3,3): 192+54+6+1+1 = 254 > 252.
Dead. -/
theorem kill_12_6_3_3_3_P1 (s1 s2 s3 s4 s5 : ℤ)
    (h1 : 192 ≤ s1) (h2 : 54 ≤ s2) (h3 : 6 ≤ s3) (h4 : 1 ≤ s4) (h5 : 1 ≤ s5)
    (htot : s1 + s2 + s3 + s4 + s5 = 252) : False := by omega

/-- Exec (iii), overflow profile C1 of type (6,6,6,3,3,3):
96+96+54+6+1+1 = 254 > 252.  Dead. -/
theorem kill_666_C1 (s1 s2 s3 s4 s5 s6 : ℤ)
    (h1 : 96 ≤ s1) (h2 : 96 ≤ s2) (h3 : 54 ≤ s3) (h4 : 6 ≤ s4)
    (h5 : 1 ≤ s5) (h6 : 1 ≤ s6)
    (htot : s1 + s2 + s3 + s4 + s5 + s6 = 252) : False := by omega

/-- Exec (iii), overflow profile C2 of type (6,6,6,3,3,3):
82+82+82+6+1+1 = 254 > 252.  Dead. -/
theorem kill_666_C2 (s1 s2 s3 s4 s5 s6 : ℤ)
    (h1 : 82 ≤ s1) (h2 : 82 ≤ s2) (h3 : 82 ≤ s3) (h4 : 6 ≤ s4)
    (h5 : 1 ≤ s5) (h6 : 1 ≤ s6)
    (htot : s1 + s2 + s3 + s4 + s5 + s6 = 252) : False := by omega

/-- Exec (i), equality profiles of type (12,6,3,3,3): the budget pins every
cycle to its minimum — the 12-cycle to ∑m² = 192 (hence all-4 blocks by
rigid_all_fours_12, hence cap-pinned, hence the residue bomb of
FloodNo3Rigidity.lean). -/
theorem rigid_forcing_12_6_3_3_3 (s1 s2 s3 s4 s5 : ℤ)
    (h1 : 192 ≤ s1) (h2 : 54 ≤ s2) (h3 : 6 ≤ s3) (h4 : 0 ≤ s4) (h5 : 0 ≤ s5)
    (htot : s1 + s2 + s3 + s4 + s5 = 252) :
    s1 = 192 ∧ s2 = 54 ∧ s3 = 6 ∧ s4 = 0 ∧ s5 = 0 := by omega

/-- Exec (iii), equality profiles C3/C4 of type (6,6,6,3,3,3): the budget
pins the two cap-pinned 6-cycles to 96 each and the third 6-cycle to 54 —
all-3 blocks by rigid_all_threes_6, then the prism argument
(FloodPrism.lean) finishes. -/
theorem rigid_forcing_666 (s1 s2 s3 s4 s5 s6 : ℤ)
    (h1 : 96 ≤ s1) (h2 : 96 ≤ s2) (h3 : 54 ≤ s3) (h4 : 6 ≤ s4)
    (h5 : 0 ≤ s5) (h6 : 0 ≤ s6)
    (htot : s1 + s2 + s3 + s4 + s5 + s6 = 252) :
    s1 = 96 ∧ s2 = 96 ∧ s3 = 54 ∧ s4 = 6 ∧ s5 = 0 ∧ s6 = 0 := by omega

end FloodSecondMoment
