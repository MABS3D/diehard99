/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! Combinatorial consequences for empty-skeleton complete labels.
The quotient-to-support and lift-to-matching reductions remain explicit
hypotheses; these results do not assert existence or impossibility of a lift. -/

namespace FloodNewEmpty

open Finset

variable {V P : Type*} [DecidableEq V] [DecidableEq P]

/-- Disjoint six-neighbour supports, avoiding the complete columns, imply
at most three complete columns in a universe of size 27. -/
theorem complete_card_le_three (ambient complete : Finset V)
    (support : V → Finset V)
    (hu : ambient.card = 27) (hc : complete ⊆ ambient)
    (hs : ∀ v ∈ complete, (support v).card = 6)
    (hd : (complete : Set V).PairwiseDisjoint support)
    (ha : ∀ v ∈ complete, support v ⊆ ambient \ complete) :
    complete.card ≤ 3 := by
  have hsub : complete.biUnion support ⊆ ambient \ complete := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := mem_biUnion.mp hx
    exact ha v hv hx
  have hcard : (complete.biUnion support).card = complete.card * 6 := by
    rw [card_biUnion hd]
    calc
      (∑ v ∈ complete, (support v).card) = ∑ _v ∈ complete, 6 :=
        sum_congr rfl hs
      _ = complete.card * 6 := by simp
  have hle := card_le_card hsub
  rw [hcard, card_sdiff_of_subset hc, hu] at hle
  omega

/-- Derivation of the disjoint-support hypotheses directly from the
nonnegative weighted quotient equation between complete columns. -/
theorem complete_bound_from_quotient (ambient complete : Finset V)
    (D : V → V → ℕ)
    (hu : ambient.card = 27) (hc : complete ⊆ ambient)
    (hdiag : ∀ v, D v v = 0) (hsym : ∀ u v, D u v = D v u)
    (hrow : ∀ u ∈ complete, (ambient.filter (fun v => 0 < D u v)).card = 6)
    (hquad : ∀ u ∈ complete, ∀ v ∈ complete, u ≠ v →
      (∑ w ∈ ambient, D u w * D w v) + D u v = 0) :
    complete.card ≤ 3 := by
  let support := fun u => ambient.filter (fun v => 0 < D u v)
  have hz : ∀ u ∈ complete, ∀ v ∈ complete, D u v = 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst v
      exact hdiag u
    · have hh := hquad u hu v hv huv
      omega
  apply complete_card_le_three ambient complete support hu hc hrow
  · intro u hu v hv huv
    apply disjoint_left.mpr
    intro x hxu hxv
    have hx := mem_filter.mp hxu
    have hy := mem_filter.mp hxv
    have hterm : D u x * D x v ≤ ∑ w ∈ ambient, D u w * D w v :=
      single_le_sum (fun w _ => Nat.zero_le (D u w * D w v)) hx.1
    have hp : 0 < D u x * D x v := by
      apply Nat.mul_pos hx.2
      rw [hsym x v]
      exact hy.2
    have hh := hquad u hu v hv huv
    omega
  · intro u hu v hv
    have hx := mem_filter.mp hv
    apply mem_sdiff.mpr
    refine ⟨hx.1, ?_⟩
    intro hv'
    have hh := hz u hu v hv'
    omega

/-- The Hall condition here follows from the actual injective assignment
of fan neighbours to non-fan partners. It is not a sufficiency assertion. -/
theorem local_partner_hall (R : Finset P) (available : Finset V)
    (partner : P → V)
    (hinj : Set.InjOn partner (R : Set P))
    (hmem : ∀ p ∈ R, partner p ∈ available) :
    R.card ≤ available.card := by
  have hs : R.image partner ⊆ available := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    exact hmem p hp
  calc
    R.card = (R.image partner).card := (card_image_iff.mpr hinj).symm
    _ ≤ available.card := card_le_card hs

/-- Two disjoint groups each containing a given point pair twice cannot
fit a remaining common-label budget of three. -/
theorem pair_budget_obstruction (left right common : Finset V)
    (hl : left ⊆ common) (hr : right ⊆ common)
    (hd : Disjoint left right)
    (hlc : 2 ≤ left.card) (hrc : 2 ≤ right.card)
    (hc : common.card ≤ 3) : False := by
  have hs : left ∪ right ⊆ common := union_subset hl hr
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd] at hh
  omega

/-- Two points each present in three of four columns occur together
in at least two columns. -/
theorem two_common_of_three_in_four (Q : Finset V) (labels : V → Finset P)
    (p q : P) (hQ : Q.card = 4)
    (hp : (Q.filter (fun v => p ∈ labels v)).card = 3)
    (hq : (Q.filter (fun v => q ∈ labels v)).card = 3) :
    2 ≤ (Q.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card := by
  let L := Q.filter (fun v => p ∈ labels v)
  let R := Q.filter (fun v => q ∈ labels v)
  have hsub : L ∪ R ⊆ Q := union_subset (filter_subset _ _) (filter_subset _ _)
  have hle := card_le_card hsub
  have heq := card_inter_add_card_union L R
  have hi : L ∩ R = Q.filter (fun v => p ∈ labels v ∧ q ∈ labels v) := by
    ext v
    simp [L, R, and_left_comm, and_assoc]
  change L.card = 3 at hp
  change R.card = 3 at hq
  rw [hi, hp, hq] at heq
  omega

/-- The O_i intersection law, with the pair-incidence witnesses kept
explicit rather than replacing their geometry by a numerical conclusion. -/
theorem omitted_intersection_card_le_one
    (O₁ O₂ : Finset P) (Q₁ Q₂ : Finset V)
    (labels : V → Finset P) (remaining : Finset V)
    (hdisj : Disjoint Q₁ Q₂)
    (hq₁ : Q₁ ⊆ remaining) (hq₂ : Q₂ ⊆ remaining)
    (hbudget : ∀ p q, p ≠ q →
      (remaining.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card ≤ 3)
    (hpair₁ : ∀ p ∈ O₁, ∀ q ∈ O₁, p ≠ q →
      2 ≤ (Q₁.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card)
    (hpair₂ : ∀ p ∈ O₂, ∀ q ∈ O₂, p ≠ q →
      2 ≤ (Q₂.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card) :
    (O₁ ∩ O₂).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  by_contra hpq
  have hp' := mem_inter.mp hp
  have hq' := mem_inter.mp hq
  apply pair_budget_obstruction
    (Q₁.filter (fun v => p ∈ labels v ∧ q ∈ labels v))
    (Q₂.filter (fun v => p ∈ labels v ∧ q ∈ labels v))
    (remaining.filter (fun v => p ∈ labels v ∧ q ∈ labels v))
  · exact filter_subset_filter _ hq₁
  · exact filter_subset_filter _ hq₂
  · exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
  · exact hpair₁ p hp'.1 q hq'.1 hpq
  · exact hpair₂ p hp'.2 q hq'.2 hpq
  · exact hbudget p q hpq

/-- The O-intersection theorem directly from the three-of-four incidence
law, disjoint Q-groups, and the actual remaining pair budget. -/
theorem omitted_intersection_from_point_counts
    (O₁ O₂ : Finset P) (Q₁ Q₂ remaining : Finset V) (labels : V → Finset P)
    (hcard₁ : Q₁.card = 4) (hcard₂ : Q₂.card = 4)
    (hdisj : Disjoint Q₁ Q₂) (hq₁ : Q₁ ⊆ remaining) (hq₂ : Q₂ ⊆ remaining)
    (hbudget : ∀ p q, p ≠ q →
      (remaining.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card ≤ 3)
    (hp₁ : ∀ p ∈ O₁, (Q₁.filter (fun v => p ∈ labels v)).card = 3)
    (hp₂ : ∀ p ∈ O₂, (Q₂.filter (fun v => p ∈ labels v)).card = 3) :
    (O₁ ∩ O₂).card ≤ 1 := by
  apply omitted_intersection_card_le_one O₁ O₂ Q₁ Q₂ labels remaining hdisj hq₁ hq₂ hbudget
  · intro p hp q hq _
    exact two_common_of_three_in_four Q₁ labels p q hcard₁ (hp₁ p hp) (hp₁ q hq)
  · intro p hp q hq _
    exact two_common_of_three_in_four Q₂ labels p q hcard₂ (hp₂ p hp) (hp₂ q hq)

/-- A closed residual matching of size two cannot consist of two
vertices in the same independent orbit. This is the local geometric
step excluding an empty-labelled double neighbour. -/
theorem no_independent_residual_pair (G : SimpleGraph V)
    (residual : Finset V) (a b : V)
    (hab : a ≠ b) (ha : a ∈ residual) (hb : b ∈ residual)
    (hcard : residual.card = 2)
    (hclosed : ∀ v ∈ residual, ∃ w ∈ residual, G.Adj v w)
    (hnonadj : ¬ G.Adj a b) : False := by
  have hsub : ({a, b} : Finset V) ⊆ residual := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  have heq : ({a, b} : Finset V) = residual := by
    apply eq_of_subset_of_card_le hsub
    simp [hcard, hab]
  obtain ⟨w, hw, haw⟩ := hclosed a ha
  rw [← heq] at hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · simpa using haw
  · exact hnonadj haw

private theorem integer_defect_nonnegative (n : ℤ) : 0 ≤ (n - 1) * (n - 2) := by
  by_cases h : n ≤ 1
  · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
  · apply mul_nonneg <;> omega

/-- The eighteen remaining columns in the two-singleton-double case:
24 incidences and at most six unordered pair occurrences force every
intersection with O to have size one or two. Pair occurrences are written
as n(n-1), so the numerical upper bound is twice six. -/
theorem singleton_outside_support_sizes (outside : Finset V)
    (labels : V → Finset P) (O : Finset P)
    (hcard : outside.card = 18)
    (hinc : ∑ v ∈ outside, ((labels v ∩ O).card : ℤ) = 24)
    (hpair : (∑ v ∈ outside, ((labels v ∩ O).card : ℤ) *
      (((labels v ∩ O).card : ℤ) - 1)) ≤ 12) :
    ∀ v ∈ outside, (labels v ∩ O).card = 1 ∨ (labels v ∩ O).card = 2 := by
  let n : V → ℤ := fun v => ((labels v ∩ O).card : ℤ)
  have hn : ∀ v, 0 ≤ (n v - 1) * (n v - 2) :=
    fun v => integer_defect_nonnegative (n v)
  have hid : (∑ v ∈ outside, (n v - 1) * (n v - 2)) =
      (∑ v ∈ outside, n v * (n v - 1)) -
      2 * (∑ v ∈ outside, n v) + 2 * outside.card := by
    calc
      _ = ∑ v ∈ outside, (n v * (n v - 1) - 2 * n v + 2) := by
        apply sum_congr rfl
        intro v _
        ring
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, mul_sum]; ring
  have hle : (∑ v ∈ outside, (n v - 1) * (n v - 2)) ≤ 0 := by
    rw [hid]
    change (∑ v ∈ outside, n v) = 24 at hinc
    change (∑ v ∈ outside, n v * (n v - 1)) ≤ 12 at hpair
    rw [hinc, hcard]
    norm_num
    omega
  intro v hv
  have ht : (n v - 1) * (n v - 2) ≤
      ∑ w ∈ outside, (n w - 1) * (n w - 2) :=
    single_le_sum (fun w _ => hn w) hv
  have hz : (n v - 1) * (n v - 2) = 0 := le_antisymm (ht.trans hle) (hn v)
  rcases mul_eq_zero.mp hz with hh | hh
  · left
    dsimp [n] at hh
    omega
  · right
    dsimp [n] at hh
    omega

/-- The four Q-supports are triples. Here the twelve-incidence identity
is retained explicitly, together with the individual point and pair
counts. No possible support assignment is enumerated. -/
theorem four_triple_supports (Q : Finset V) (O : Finset P)
    (labels : V → Finset P) (hQ : Q.card = 4) (hO : O.card = 4)
    (hp : ∀ p ∈ O, (Q.filter (fun v => p ∈ labels v)).card = 3)
    (hpq : ∀ p ∈ O, ∀ q ∈ O, p ≠ q →
      (Q.filter (fun v => p ∈ labels v ∧ q ∈ labels v)).card = 2)
    (hinc : ∑ v ∈ Q, (labels v ∩ O).card = 12) :
    ∀ v ∈ Q, (labels v ∩ O).card = 3 := by
  have hmin : ∀ v ∈ Q, 3 ≤ (labels v ∩ O).card := by
    intro v hv
    have hmissing : (O \ labels v).card ≤ 1 := by
      rw [card_le_one]
      intro p hp' q hq'
      by_contra hne
      have hpO := (mem_sdiff.mp hp').1
      have hqO := (mem_sdiff.mp hq').1
      have hpv := (mem_sdiff.mp hp').2
      have hqv := (mem_sdiff.mp hq').2
      have he : (Q.erase v).card = 3 := by rw [card_erase_of_mem hv, hQ]
      have ep : Q.filter (fun w => p ∈ labels w) = Q.erase v := by
        apply eq_of_subset_of_card_le
        · intro w hw
          have hh := mem_filter.mp hw
          apply mem_erase.mpr
          refine ⟨?_, hh.1⟩
          intro heq
          subst w
          exact hpv hh.2
        · rw [hp p hpO, he]
      have eq : Q.filter (fun w => q ∈ labels w) = Q.erase v := by
        apply eq_of_subset_of_card_le
        · intro w hw
          have hh := mem_filter.mp hw
          apply mem_erase.mpr
          refine ⟨?_, hh.1⟩
          intro heq
          subst w
          exact hqv hh.2
        · rw [hp q hqO, he]
      have ei : Q.filter (fun w => p ∈ labels w ∧ q ∈ labels w) = Q.erase v := by
        calc
          _ = (Q.filter (fun w => p ∈ labels w)) ∩
              (Q.filter (fun w => q ∈ labels w)) := by
            ext w
            simp [and_left_comm, and_assoc]
          _ = _ := by rw [ep, eq, inter_self]
      have hh := hpq p hpO q hqO hne
      rw [ei, he] at hh
      omega
    have hc := card_sdiff_add_card_inter O (labels v)
    rw [hO, inter_comm O (labels v)] at hc
    omega
  have hs : (∑ v ∈ Q, ((labels v ∩ O).card - 3)) = 0 := by
    rw [sum_tsub_distrib Q (fun v hv => hmin v hv)]
    simp [hinc, hQ]
  intro v hv
  have hh : (labels v ∩ O).card - 3 ≤
      ∑ w ∈ Q, ((labels w ∩ O).card - 3) :=
    single_le_sum (fun w _ => Nat.zero_le ((labels w ∩ O).card - 3)) hv
  have hl := hmin v hv
  omega

end FloodNewEmpty
