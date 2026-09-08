/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodNo3Rigidity.lean — the NO-3-CONSECUTIVE LAW and the RESIDUE BOMBS of
the flood (flood-spectrum.tex, Round 6 Lemma no3 and Round 7 Lemma rigid,
culminating in the ℓ = 12 residue bomb of Theorem exec (i)).

Layer A (matrix side, over ℝ — hypotheses are the Tier-2 outputs of
FloodBlocks.lean, restated verbatim):
  * no_three_consecutive — THE CHORD-PROOF: from the block-(1,2) identity
    M·D = 6J − 3M (block12), entrywise nonnegativity of D, and 0/1 entries
    of M, no point lies in three consecutive blocks of any cycle
    (consecutive = joined by D-entries ≥ 2, chords or not).
  * pair_capacity — from M·Mᵀ = 6J + 6I (block11): every pair of distinct
    points lies in EXACTLY 6 common blocks.
  * twelve_cycle_bomb — THE COMPOSED KILL: a 12-cycle all of whose six point
    patterns are extremal no-3-consecutive 8-subsets forces two points into
    ≥ 8 common blocks, against pair capacity 6.  No cap-pinned 12-cycle.

Layer B (cyclic combinatorics, kernel-verified `decide` — no axioms):
  * cap5/cap6/cap9/cap12 — max no-3-consecutive subset of ℤ/ℓ has
    ≤ ⌊2ℓ/3⌋ elements (τ_C(p) ≤ ⌊2ℓ/3⌋ of Lemma no3)
  * extremal12 — the extremal 8-subsets of ℤ/12 are exactly the three
    complements of the residue classes mod 3
  * extremal6_balanced — the balanced extremal 4-subsets of ℤ/6 are the
    three opposite-pair complements {z, z+3}
  * overlap6 — same-class pairs overlap in 4 blocks, different-class in 2
  * extremal5 — the extremal 3-subsets of ℤ/5 are the five rotations of
    {0,1,3}; overlap5 — distinct ones overlap in 1 or 2
  * residue_bomb_patterns — pigeonhole: six extremal 8-patterns on ℤ/12
    contain two equal ones, overlapping in 8 blocks

The τ-side pinch (cap-pinned ⟹ every point extremal) is
FloodSecondMoment.pinned_at_cap with cap = ⌊2ℓ/3⌋.
-/

import Mathlib

namespace FloodNo3

open Matrix

/-- All-ones matrix (same shape as FloodBlocks.J). -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-! ### Layer A: the chord-proof and the pair capacity -/

/-- THE NO-3-CONSECUTIVE LAW (chord-proof).  Hypotheses: the block-(1,2)
identity M·D = 6J − 3M (the exact output of FloodBlocks.block12), entrywise
nonnegativity of D, 0/1 entries of M.  If u−, u, u+ are three blocks with
D(u−,u) ≥ 2 and D(u+,u) ≥ 2 (consecutive along a cycle of the 2-regular
graph B — chords only help), no point p lies in all three: the p-entry of
the local law would read 3 + 2 + 2 = 7 > 6. -/
theorem no_three_consecutive {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (h12 : M * D = (6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M)
    (hM01 : ∀ p b, M p b = 0 ∨ M p b = 1)
    (hDnn : ∀ a b, 0 ≤ D a b)
    (p : Fin k) (u um up : Fin m) (hne : um ≠ up)
    (h2m : 2 ≤ D um u) (h2p : 2 ≤ D up u)
    (hMm : M p um = 1) (hMp : M p up = 1) (hMu : M p u = 1) : False := by
  have hlaw : ∑ b, M p b * D b u = 6 - 3 * M p u := by
    have h := congrFun (congrFun h12 p) u
    simpa [Matrix.mul_apply, J, Matrix.sub_apply, Matrix.smul_apply,
           Matrix.of_apply, smul_eq_mul] using h
  have hsub : ∑ b ∈ ({um, up} : Finset (Fin m)), M p b * D b u
      ≤ ∑ b, M p b * D b u := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    rcases hM01 p b with h0 | h1
    · rw [h0]; simp
    · rw [h1, one_mul]; exact hDnn b u
  rw [Finset.sum_pair hne, hMm, hMp, one_mul, one_mul, hlaw, hMu] at hsub
  linarith

/-- PAIR CAPACITY.  From M·Mᵀ = 6J + 6I (the exact output of
FloodBlocks.block11): two distinct points lie in exactly 6 common blocks. -/
theorem pair_capacity {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℝ)
    (h11 : M * Mᵀ = (6 : ℝ) • J (Fin k) (Fin k) + (6 : ℝ) • 1)
    (p q : Fin k) (hpq : p ≠ q) :
    ∑ b, M p b * M q b = 6 := by
  have h := congrFun (congrFun h11 p) q
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
         Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul,
         Matrix.one_apply_ne hpq] using h

/-! ### Round 8: the entrywise path-mass cap (Lemma pathcap, thm:noc4,
thm:c3disj).  The quotient identity read ENTRYWISE off-diagonal. -/

/-- THE PATH-MASS IDENTITY.  From D² + D = 6J + 12I − MᵀM (block22)
entrywise at u ≠ v:  Σ_w D(u,w)D(w,v) + D(u,v) = 6 − Σ_p M(p,u)M(p,v). -/
theorem path_mass_exact {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (u v : Fin m) (huv : u ≠ v) :
    (∑ w, D u w * D w v) + D u v = 6 - ∑ p, M p u * M p v := by
  have h := congrFun (congrFun hq u) v
  simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
         Matrix.smul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
         smul_eq_mul, Matrix.one_apply_ne huv] using h

/-- THE PATH-MASS CAP: with M entrywise nonnegative, the total D-path mass
between two distinct blocks plus their direct D-entry is at most 6. -/
theorem path_mass_cap {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (hMnn : ∀ p b, 0 ≤ M p b)
    (u v : Fin m) (huv : u ≠ v) :
    (∑ w, D u w * D w v) + D u v ≤ 6 := by
  have h := path_mass_exact M D hq u v huv
  have hnn : 0 ≤ ∑ p, M p u * M p v :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (hMnn p u) (hMnn p v))
  linarith

/-- NO 4-CYCLES (thm:noc4).  Two distinct intermediate blocks each joined
to both u and v by D-entries ≥ 2 (the two B-paths across a 4-cycle) carry
path mass ≥ 8 > 6.  Every cycle type containing a part 4 is empty. -/
theorem no_four_cycle {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (hMnn : ∀ p b, 0 ≤ M p b) (hDnn : ∀ a b, 0 ≤ D a b)
    (u v w1 w2 : Fin m) (huv : u ≠ v) (hw : w1 ≠ w2)
    (h1 : 2 ≤ D u w1) (h2 : 2 ≤ D w1 v)
    (h3 : 2 ≤ D u w2) (h4 : 2 ≤ D w2 v) : False := by
  have hcap := path_mass_cap M D hq hMnn u v huv
  have hsub : ∑ w ∈ ({w1, w2} : Finset (Fin m)), D u w * D w v
      ≤ ∑ w, D u w * D w v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    exact mul_nonneg (hDnn u b) (hDnn b v)
  rw [Finset.sum_pair hw] at hsub
  have p1 : 4 ≤ D u w1 * D w1 v := by nlinarith [hDnn u w1, hDnn w1 v]
  have p2 : 4 ≤ D u w2 * D w2 v := by nlinarith [hDnn u w2, hDnn w2 v]
  have := hDnn u v
  linarith

/-- 3-CYCLE DISJOINTNESS (thm:c3disj).  Adjacent blocks of a triangle of
2-entries (D(u,v) = D(u,w) = D(w,v) = 2) share no point: the path mass
through w plus the direct entry already fills the cap, so
Σ_p M(p,u)M(p,v) ≤ 0, and nonnegativity makes every term vanish. -/
theorem three_cycle_disjoint {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (hMnn : ∀ p b, 0 ≤ M p b) (hDnn : ∀ a b, 0 ≤ D a b)
    (u v w : Fin m) (huv : u ≠ v)
    (h1 : 2 ≤ D u w) (h2 : 2 ≤ D w v) (h3 : 2 ≤ D u v) :
    ∀ p, M p u * M p v = 0 := by
  have hex := path_mass_exact M D hq u v huv
  have hsub : ∑ x ∈ ({w} : Finset (Fin m)), D u x * D x v
      ≤ ∑ x, D u x * D x v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    exact mul_nonneg (hDnn u b) (hDnn b v)
  rw [Finset.sum_singleton] at hsub
  have p1 : 4 ≤ D u w * D w v := by nlinarith [hDnn u w, hDnn w v]
  have hle : ∑ p, M p u * M p v ≤ 0 := by linarith
  have hnn : ∀ p ∈ Finset.univ, 0 ≤ M p u * M p v :=
    fun p _ => mul_nonneg (hMnn p u) (hMnn p v)
  have hz : ∑ p, M p u * M p v = 0 :=
    le_antisymm hle (Finset.sum_nonneg hnn)
  intro p
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz p (Finset.mem_univ p)

/-! ### Round 8b: three-cycle saturation (thm:c3sat).  The zero slack of
the entrywise walk bound, counted over the external blocks: every
3-cycle has total mass exactly 6 and receives exactly one A-edge from
every external block. -/

/-- Individual walk terms vanish: in a triangle of 2-entries, every
two-step walk between two of its blocks through ANY intermediate other
than the third block has weight zero (the cap is already filled). -/
theorem walk_term_vanishes {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (hMnn : ∀ p b, 0 ≤ M p b) (hDnn : ∀ a b, 0 ≤ D a b)
    (u v w : Fin m) (huv : u ≠ v)
    (h1 : 2 ≤ D u w) (h2 : 2 ≤ D w v) (h3 : 2 ≤ D u v)
    (x : Fin m) (hxw : x ≠ w) :
    D u x * D x v = 0 := by
  have hex := path_mass_exact M D hq u v huv
  have hsub : ∑ y ∈ ({w, x} : Finset (Fin m)), D u y * D y v
      ≤ ∑ y, D u y * D y v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    exact mul_nonneg (hDnn u b) (hDnn b v)
  rw [Finset.sum_pair (Ne.symm hxw)] at hsub
  have p1 : 4 ≤ D u w * D w v := by nlinarith [hDnn u w, hDnn w v]
  have pnn : 0 ≤ D u x * D x v := mul_nonneg (hDnn u x) (hDnn x v)
  have hM : 0 ≤ ∑ p, M p u * M p v :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (hMnn p u) (hMnn p v))
  have hle : D u x * D x v ≤ 0 := by linarith
  exact le_antisymm hle pnn

set_option maxHeartbeats 1000000 in
/-- THREE-CYCLE SATURATION (thm:c3sat).  For a triangle of 2-entries in
the 27-block quotient (a 3-cycle of B), with 0/1 incidences, zero
diagonal, external D-entries ≤ 1 (the two 2-entries of each row lie in
the triangle), and the row sums D𝟙 = 14·𝟙 − m:  the three block masses
sum to EXACTLY 6, and every external block carries exactly one A-edge
into the triangle. -/
theorem three_cycle_saturation
    (M : Matrix (Fin 6) (Fin 27) ℝ) (D : Matrix (Fin 27) (Fin 27) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin 27) (Fin 27)
      + (12 : ℝ) • (1 : Matrix (Fin 27) (Fin 27) ℝ) - Mᵀ * M)
    (hDsym : D.IsSymm)
    (hMnn : ∀ p b, 0 ≤ M p b) (hM01 : ∀ p b, M p b = 0 ∨ M p b = 1)
    (hDnn : ∀ a b, 0 ≤ D a b)
    (u1 u2 u3 : Fin 27) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hd12 : D u1 u2 = 2) (hd13 : D u1 u3 = 2) (hd23 : D u2 u3 = 2)
    (hdiag : ∀ a, D a a = 0)
    (hext1 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → D u1 x ≤ 1)
    (hext2 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → D u2 x ≤ 1)
    (hext3 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → D u3 x ≤ 1)
    (hrow1 : ∑ x, D u1 x = 14 - ∑ p, M p u1)
    (hrow2 : ∑ x, D u2 x = 14 - ∑ p, M p u2)
    (hrow3 : ∑ x, D u3 x = 14 - ∑ p, M p u3) :
    ((∑ p, M p u1) + (∑ p, M p u2) + (∑ p, M p u3) = 6)
    ∧ ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 →
        D u1 x + D u2 x + D u3 x = 1 := by
  have hsymE : ∀ a b, D a b = D b a := by
    intro a b
    have h := congrFun (congrFun hDsym b) a
    simpa [Matrix.transpose_apply] using h
  have hMle : ∀ p b, M p b ≤ 1 := by
    intro p b
    rcases hM01 p b with h | h <;> simp [h]
  -- the triangle and its exterior
  set S : Finset (Fin 27) := {u1, u2, u3} with hS
  have hu1S : u1 ∉ ({u2, u3} : Finset (Fin 27)) := by
    simp [Finset.mem_insert, Finset.mem_singleton, h12, h13]
  have hcardS : S.card = 3 := by
    rw [hS, Finset.card_insert_of_notMem hu1S, Finset.card_pair h23]
  set T : Finset (Fin 27) := Finset.univ \ S with hT
  have hcardT : T.card = 24 := by
    rw [hT, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
    omega
  have hmemT : ∀ x ∈ T, x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 := by
    intro x hx
    rw [hT, Finset.mem_sdiff, hS] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hx.2
  -- external row sums: ∑_{x ∈ T} D uᵢ x = 10 − mᵢ
  have hSsum1 : ∑ x ∈ S, D u1 x = 4 := by
    rw [hS, Finset.sum_insert hu1S, Finset.sum_pair h23, hdiag u1, hd12,
        hd13]
    norm_num
  have hSsum2 : ∑ x ∈ S, D u2 x = 4 := by
    rw [hS, Finset.sum_insert hu1S, Finset.sum_pair h23, hdiag u2, hd23]
    rw [hsymE u2 u1, hd12]
    norm_num
  have hSsum3 : ∑ x ∈ S, D u3 x = 4 := by
    rw [hS, Finset.sum_insert hu1S, Finset.sum_pair h23, hdiag u3]
    rw [hsymE u3 u1, hd13, hsymE u3 u2, hd23]
    norm_num
  have hTsum1 : ∑ x ∈ T, D u1 x = 10 - ∑ p, M p u1 := by
    have h := Finset.sum_sdiff (f := fun x => D u1 x)
      (Finset.subset_univ S)
    rw [← hT, hSsum1, hrow1] at h
    linarith
  have hTsum2 : ∑ x ∈ T, D u2 x = 10 - ∑ p, M p u2 := by
    have h := Finset.sum_sdiff (f := fun x => D u2 x)
      (Finset.subset_univ S)
    rw [← hT, hSsum2, hrow2] at h
    linarith
  have hTsum3 : ∑ x ∈ T, D u3 x = 10 - ∑ p, M p u3 := by
    have h := Finset.sum_sdiff (f := fun x => D u3 x)
      (Finset.subset_univ S)
    rw [← hT, hSsum3, hrow3] at h
    linarith
  -- neighbourhood disjointness: each external block sees ≤ 1 of the three
  have hone : ∀ x ∈ T, D u1 x + D u2 x + D u3 x ≤ 1 := by
    intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := hmemT x hx
    have w12 : D u1 x * D x u2 = 0 := by
      refine walk_term_vanishes M D hq hMnn hDnn u1 u2 u3 h12 ?_ ?_ ?_ x hx3
      · exact le_of_eq hd13.symm
      · rw [hsymE u3 u2]; exact le_of_eq hd23.symm
      · exact le_of_eq hd12.symm
    have w13 : D u1 x * D x u3 = 0 := by
      refine walk_term_vanishes M D hq hMnn hDnn u1 u3 u2 h13 ?_ ?_ ?_ x hx2
      · exact le_of_eq hd12.symm
      · exact le_of_eq hd23.symm
      · exact le_of_eq hd13.symm
    have w23 : D u2 x * D x u3 = 0 := by
      refine walk_term_vanishes M D hq hMnn hDnn u2 u3 u1 h23 ?_ ?_ ?_ x hx1
      · rw [hsymE u2 u1]; exact le_of_eq hd12.symm
      · exact le_of_eq hd13.symm
      · exact le_of_eq hd23.symm
    rw [hsymE x u2] at w12
    rw [hsymE x u3] at w13
    rw [hsymE x u3] at w23
    have b1 := hext1 x hx1 hx2 hx3
    have b2 := hext2 x hx1 hx2 hx3
    have b3 := hext3 x hx1 hx2 hx3
    have n1 := hDnn u1 x
    have n2 := hDnn u2 x
    have n3 := hDnn u3 x
    rcases mul_eq_zero.mp w12 with h | h <;>
      rcases mul_eq_zero.mp w23 with g | g <;>
        rcases mul_eq_zero.mp w13 with f | f <;> linarith
  -- count over the 24 external blocks
  have hcount : ∑ x ∈ T, (D u1 x + D u2 x + D u3 x) ≤ 24 := by
    have h := Finset.sum_le_card_nsmul T _ 1 hone
    rw [hcardT] at h
    simpa using h
  have hsplitT : ∑ x ∈ T, (D u1 x + D u2 x + D u3 x)
      = (∑ x ∈ T, D u1 x) + (∑ x ∈ T, D u2 x) + ∑ x ∈ T, D u3 x := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- lower half: μ ≥ 6
  have hge : 6 ≤ (∑ p, M p u1) + (∑ p, M p u2) + (∑ p, M p u3) := by
    rw [hsplitT, hTsum1, hTsum2, hTsum3] at hcount
    linarith
  -- upper half: μ ≤ 6 from pointwise disjointness of the three blocks
  have d12 : ∀ p, M p u1 * M p u2 = 0 := by
    refine three_cycle_disjoint M D hq hMnn hDnn u1 u2 u3 h12 ?_ ?_ ?_
    · exact le_of_eq hd13.symm
    · rw [hsymE u3 u2]; exact le_of_eq hd23.symm
    · exact le_of_eq hd12.symm
  have d13 : ∀ p, M p u1 * M p u3 = 0 := by
    refine three_cycle_disjoint M D hq hMnn hDnn u1 u3 u2 h13 ?_ ?_ ?_
    · exact le_of_eq hd12.symm
    · exact le_of_eq hd23.symm
    · exact le_of_eq hd13.symm
  have d23 : ∀ p, M p u2 * M p u3 = 0 := by
    refine three_cycle_disjoint M D hq hMnn hDnn u2 u3 u1 h23 ?_ ?_ ?_
    · rw [hsymE u2 u1]; exact le_of_eq hd12.symm
    · exact le_of_eq hd13.symm
    · exact le_of_eq hd23.symm
  have hle : (∑ p, M p u1) + (∑ p, M p u2) + (∑ p, M p u3) ≤ 6 := by
    have hp : ∀ p : Fin 6, M p u1 + M p u2 + M p u3 ≤ 1 := by
      intro p
      have b1 := hMle p u1
      have b2 := hMle p u2
      have b3 := hMle p u3
      have n1 := hMnn p u1
      have n2 := hMnn p u2
      have n3 := hMnn p u3
      rcases mul_eq_zero.mp (d12 p) with h | h <;>
        rcases mul_eq_zero.mp (d23 p) with g | g <;>
          rcases mul_eq_zero.mp (d13 p) with f | f <;> linarith
    calc (∑ p, M p u1) + (∑ p, M p u2) + (∑ p, M p u3)
        = ∑ p, (M p u1 + M p u2 + M p u3) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ∑ _p : Fin 6, (1 : ℝ) := Finset.sum_le_sum (fun p _ => hp p)
      _ = 6 := by simp
  have hmu : (∑ p, M p u1) + (∑ p, M p u2) + (∑ p, M p u3) = 6 :=
    le_antisymm hle hge
  refine ⟨hmu, ?_⟩
  -- the equality pinches every external block to exactly one edge
  intro x hx1 hx2 hx3
  have hxT : x ∈ T := by
    rw [hT, Finset.mem_sdiff, hS]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp [Finset.mem_insert, Finset.mem_singleton, hx1, hx2, hx3]
  have htot : ∑ y ∈ T, (D u1 y + D u2 y + D u3 y) = 24 := by
    rw [hsplitT, hTsum1, hTsum2, hTsum3]
    linarith
  have hz : ∑ y ∈ T, ((1 : ℝ) - (D u1 y + D u2 y + D u3 y)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcardT, htot]
    simp
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y hy => by have := hone y hy; linarith)).mp hz x hxT
  linarith

/-! ### Layer B: cyclic combinatorics by kernel decide -/

/-- No three cyclically consecutive elements. -/
def No3 {l : ℕ} [NeZero l] (f : Fin l → Bool) : Prop :=
  ∀ i : Fin l, ¬(f i = true ∧ f (i + 1) = true ∧ f (i + 1 + 1) = true)

instance {l : ℕ} [NeZero l] (f : Fin l → Bool) : Decidable (No3 f) := by
  unfold No3; infer_instance

/-- Number of elements (true positions). -/
def cnt {l : ℕ} (f : Fin l → Bool) : ℕ := ∑ i, if f i then 1 else 0

/-- Number of common elements of two subsets. -/
def cnt2 {l : ℕ} (f g : Fin l → Bool) : ℕ :=
  ∑ i, if f i && g i then 1 else 0

set_option maxHeartbeats 1000000 in
/-- τ-cap at ℓ = 5: no-3-consecutive subsets of ℤ/5 have ≤ 3 elements. -/
theorem cap5 : ∀ f : Fin 5 → Bool, No3 f → cnt f ≤ 3 := by decide

set_option maxHeartbeats 1000000 in
/-- τ-cap at ℓ = 6: no-3-consecutive subsets of ℤ/6 have ≤ 4 elements. -/
theorem cap6 : ∀ f : Fin 6 → Bool, No3 f → cnt f ≤ 4 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- τ-cap at ℓ = 9: no-3-consecutive subsets of ℤ/9 have ≤ 6 elements. -/
theorem cap9 : ∀ f : Fin 9 → Bool, No3 f → cnt f ≤ 6 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- τ-cap at ℓ = 12: no-3-consecutive subsets of ℤ/12 have ≤ 8 elements. -/
theorem cap12 : ∀ f : Fin 12 → Bool, No3 f → cnt f ≤ 8 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- EXTREMAL RIGIDITY at ℓ = 12: the extremal (8-element) no-3-consecutive
subsets of ℤ/12 are exactly the three complements of the residue classes
mod 3 (the rotations of the period-3 pattern 110110…). -/
theorem extremal12 : ∀ f : Fin 12 → Bool, No3 f → cnt f = 8 →
    ∃ r : Fin 3, ∀ i : Fin 12, f i = false ↔ (i : ℕ) % 3 = (r : ℕ) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- EXTREMAL RIGIDITY at ℓ = 6 (balanced): a 4-element no-3-consecutive
subset of ℤ/6 with two even and two odd positions is the complement of an
opposite pair {z, z+3}. -/
theorem extremal6_balanced : ∀ f : Fin 6 → Bool, No3 f → cnt f = 4 →
    ((if f 0 then 1 else 0) + (if f 2 then 1 else 0)
      + (if f 4 then 1 else 0) : ℕ) = 2 →
    ∃ z : Fin 3, ∀ i : Fin 6,
      f i = false ↔ ((i : ℕ) = (z : ℕ) ∨ (i : ℕ) = (z : ℕ) + 3) := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- OVERLAPS at ℓ = 6: two balanced extremal 4-subsets overlap in 4 blocks
iff pointwise equal (same class), else in exactly 2 (the orthogonal (2,2,2)
matching structure of Lemma rigid). -/
theorem overlap6 : ∀ f g : Fin 6 → Bool,
    No3 f → cnt f = 4 →
    ((if f 0 then 1 else 0) + (if f 2 then 1 else 0)
      + (if f 4 then 1 else 0) : ℕ) = 2 →
    No3 g → cnt g = 4 →
    ((if g 0 then 1 else 0) + (if g 2 then 1 else 0)
      + (if g 4 then 1 else 0) : ℕ) = 2 →
    ((∀ i, f i = g i) ∧ cnt2 f g = 4)
      ∨ ((∃ i, f i ≠ g i) ∧ cnt2 f g = 2) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- EXTREMAL RIGIDITY at ℓ = 5: the extremal (3-element) no-3-consecutive
subsets of ℤ/5 are the five rotations of {0,1,3}. -/
theorem extremal5 : ∀ f : Fin 5 → Bool, No3 f → cnt f = 3 →
    ∃ z : Fin 5, ∀ i : Fin 5,
      f i = true ↔ (i = z ∨ i = z + 1 ∨ i = z + 1 + 1 + 1) := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- OVERLAPS at ℓ = 5: two pointwise-distinct extremal 3-subsets of ℤ/5
overlap in 1 or 2 elements. -/
theorem overlap5 : ∀ f g : Fin 5 → Bool,
    No3 f → cnt f = 3 → No3 g → cnt g = 3 → (∃ i, f i ≠ g i) →
    cnt2 f g = 1 ∨ cnt2 f g = 2 := by
  decide +kernel

/-- THE RESIDUE BOMB (pattern side).  Six extremal 8-patterns on ℤ/12 (one
per point of a cap-pinned 12-cycle) pigeonhole into the three residue
classes: two points carry the SAME pattern and hence share 8 blocks of the
cycle. -/
theorem residue_bomb_patterns (pat : Fin 6 → (Fin 12 → Bool))
    (h1 : ∀ p, No3 (pat p)) (h2 : ∀ p, cnt (pat p) = 8) :
    ∃ p q : Fin 6, p ≠ q ∧ cnt2 (pat p) (pat q) = 8 := by
  have hres : ∀ p, ∃ r : Fin 3,
      ∀ i, pat p i = false ↔ (i : ℕ) % 3 = (r : ℕ) :=
    fun p => extremal12 (pat p) (h1 p) (h2 p)
  choose res hspec using hres
  obtain ⟨p, _, q, _, hpq, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 6)))
      (t := (Finset.univ : Finset (Fin 3)))
      (by simp) (fun a _ => Finset.mem_univ (res a))
  have hsame : ∀ i, pat p i = pat q i := by
    intro i
    have hiff : pat p i = false ↔ pat q i = false := by
      rw [hspec p i, heq, ← hspec q i]
    cases hb : pat p i <;> cases hc : pat q i <;> simp_all
  refine ⟨p, q, hpq, ?_⟩
  have hfe : pat p = pat q := funext hsame
  have hself : cnt2 (pat p) (pat p) = cnt (pat p) := by
    unfold cnt2 cnt
    exact Finset.sum_congr rfl (fun i _ => by cases pat p i <;> simp)
  rw [← hfe, hself, h2 p]

/-! ### The composed kill: no cap-pinned 12-cycle -/

/-- THE TWELVE-CYCLE BOMB (Theorem exec (i), final step).  Data: the pair
capacity identity (block11), 0/1 entries of M, an injective indexing ι of
the twelve blocks of a cycle, and each point's Boolean pattern on the cycle
(pat p i ⟺ point p lies in block ι i).  If every pattern is an extremal
no-3-consecutive 8-subset (which cap-pinning μ = 48 forces via
FloodSecondMoment.pinned_at_cap and the chord-proof), the configuration is
impossible: two points would share ≥ 8 > 6 blocks. -/
theorem twelve_cycle_bomb {m : ℕ} (M : Matrix (Fin 6) (Fin m) ℝ)
    (h11 : M * Mᵀ = (6 : ℝ) • J (Fin 6) (Fin 6) + (6 : ℝ) • 1)
    (hM01 : ∀ p b, M p b = 0 ∨ M p b = 1)
    (ι : Fin 12 → Fin m) (hι : Function.Injective ι)
    (pat : Fin 6 → Fin 12 → Bool)
    (hpat : ∀ p i, pat p i = true ↔ M p (ι i) = 1)
    (hno3 : ∀ p, No3 (pat p)) (hcnt : ∀ p, cnt (pat p) = 8) : False := by
  obtain ⟨p, q, hpq, h8⟩ := residue_bomb_patterns pat hno3 hcnt
  have hcap := pair_capacity M h11 p q hpq
  -- each matrix entry on the cycle is the indicator of its pattern bit
  have hval : ∀ (x : Fin 6) (i : Fin 12),
      M x (ι i) = (if pat x i then (1 : ℝ) else 0) := by
    intro x i
    cases hpx : pat x i
    · rcases hM01 x (ι i) with h0 | h1
      · rw [h0]; simp
      · have h2 := (hpat x i).mpr h1
        rw [h2] at hpx
        simp at hpx
    · rw [(hpat x i).mp hpx]; simp
  have hterm : ∀ i : Fin 12, M p (ι i) * M q (ι i)
      = (if pat p i && pat q i then (1 : ℝ) else 0) := by
    intro i
    rw [hval p i, hval q i]
    cases pat p i <;> cases pat q i <;> simp
  -- the cycle-restricted sum is the overlap count = 8
  have hs12 : ∑ i : Fin 12, M p (ι i) * M q (ι i) = 8 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    have hcast : ∑ i : Fin 12, (if pat p i && pat q i then (1 : ℝ) else 0)
        = ((cnt2 (pat p) (pat q) : ℕ) : ℝ) := by
      unfold cnt2
      push_cast
      exact Finset.sum_congr rfl (fun i _ => by
        cases (pat p i && pat q i) <;> simp)
    rw [hcast, h8]
    norm_num
  -- and it is dominated by the full sum = pair capacity 6
  have himg : ∑ b ∈ Finset.univ.image ι, M p b * M q b
      = ∑ i : Fin 12, M p (ι i) * M q (ι i) :=
    Finset.sum_image (fun x _ y _ h => hι h)
  have hle : ∑ i : Fin 12, M p (ι i) * M q (ι i) ≤ ∑ b, M p b * M q b := by
    rw [← himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    rcases hM01 p b with h0 | h1
    · rw [h0]; simp
    · rcases hM01 q b with g0 | g1
      · rw [g0]; simp
      · rw [h1, g1]; norm_num
  rw [hs12, hcap] at hle
  linarith

end FloodNo3
