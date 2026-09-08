/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-! Finite-incidence and graph lemmas for the skeleton obstructions.
The SRG-to-skeleton incidence identities remain external inputs. -/

namespace FloodNewSkeleton

open Finset BigOperators

variable {B P : Type*} [DecidableEq B] [DecidableEq P]

/-- Double count actual point-label incidences. -/
theorem incidence_double_count (blocks : Finset B) (points : Finset P)
    (labels : B → Finset P) :
    (∑ u ∈ blocks, (labels u ∩ points).card) =
      ∑ p ∈ points, (blocks.filter (fun u => p ∈ labels u)).card := by
  calc
    _ = ∑ u ∈ blocks, ∑ p ∈ points, if p ∈ labels u then 1 else 0 := by
      apply sum_congr rfl
      intro u _
      simp [inter_comm]
    _ = ∑ p ∈ points, ∑ u ∈ blocks, if p ∈ labels u then 1 else 0 := sum_comm
    _ = _ := by simp

/-- Double count unordered point pairs in actual labels. -/
theorem pair_incidence_double_count (blocks : Finset B) (W : Finset P)
    (labels : B → Finset P) :
    (∑ u ∈ blocks, Nat.choose (labels u ∩ W).card 2) =
      ∑ pair ∈ W.powersetCard 2, (blocks.filter (fun u => pair ⊆ labels u)).card := by
  have hsub : ∀ u, (labels u ∩ W).powersetCard 2 ⊆ W.powersetCard 2 := by
    intro u pair hp
    obtain ⟨hh, hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hh.trans inter_subset_right, hc⟩
  calc
    _ = ∑ u ∈ blocks, (((labels u ∩ W).powersetCard 2) ∩ W.powersetCard 2).card := by
      apply sum_congr rfl
      intro u _
      rw [inter_eq_left.mpr (hsub u), card_powersetCard]
    _ = ∑ pair ∈ W.powersetCard 2,
        (blocks.filter (fun u => pair ∈ (labels u ∩ W).powersetCard 2)).card :=
      incidence_double_count blocks (W.powersetCard 2) (fun u => (labels u ∩ W).powersetCard 2)
    _ = _ := by
      apply sum_congr rfl
      intro pair hp
      obtain ⟨hpW, hpC⟩ := mem_powersetCard.mp hp
      congr 1
      ext u
      simp [mem_powersetCard, subset_inter_iff, hpW, hpC]

/-- Twelve labels through an isolated point, each with at most three
other points, need at least six labels with exactly three other points. -/
theorem isolated_point_capacity (blocks : Finset B) (others : Finset P)
    (labels : B → Finset P) (hb : blocks.card = 12) (hp : others.card = 5)
    (hpoint : ∀ p ∈ others, (blocks.filter (fun u => p ∈ labels u)).card = 6)
    (hsize : ∀ u ∈ blocks, (labels u ∩ others).card ≤ 3) :
    6 ≤ (blocks.filter (fun u => (labels u ∩ others).card = 3)).card := by
  have hinc : (∑ u ∈ blocks, (labels u ∩ others).card) = 30 := by
    rw [incidence_double_count]
    calc
      _ = ∑ _p ∈ others, 6 := sum_congr rfl hpoint
      _ = 30 := by simp [hp]
  have hlocal : ∀ u ∈ blocks, (labels u ∩ others).card ≤
      2 + if (labels u ∩ others).card = 3 then 1 else 0 := by
    intro u hu
    have hh := hsize u hu
    by_cases he : (labels u ∩ others).card = 3 <;> simp [he] <;> omega
  have hh := sum_le_sum hlocal
  simp [sum_add_distrib, hb, hinc] at hh
  omega

/-- Exact union formula when every label meets W in at most two points.
The pair term counts actual unordered pairs inside each intersection. -/
theorem union_formula_at_most_two (blocks : Finset B) (W : Finset P)
    (labels : B → Finset P)
    (hsize : ∀ u ∈ blocks, (labels u ∩ W).card ≤ 2) :
    (blocks.filter (fun u => (labels u ∩ W).Nonempty)).card +
      (∑ u ∈ blocks, Nat.choose (labels u ∩ W).card 2) =
      ∑ u ∈ blocks, (labels u ∩ W).card := by
  have hp : ∀ u ∈ blocks,
      (if (labels u ∩ W).Nonempty then 1 else 0) +
        Nat.choose (labels u ∩ W).card 2 = (labels u ∩ W).card := by
    intro u hu
    have hh := hsize u hu
    have hn : (labels u ∩ W).card = 0 ∨ (labels u ∩ W).card = 1 ∨
        (labels u ∩ W).card = 2 := by omega
    simp only [← card_pos]
    rcases hn with hn | hn | hn <;> rw [hn] <;> norm_num
  have hh := sum_congr rfl hp
  simpa [sum_add_distrib] using hh

/-- The C4 numerical moments contradict a 27-column incidence family,
after the actual finite union formula has been proved. -/
theorem c4_moment_obstruction (blocks : Finset B) (W : Finset P)
    (labels : B → Finset P) (hb : blocks.card = 27)
    (hsize : ∀ u ∈ blocks, (labels u ∩ W).card ≤ 2)
    (hinc : (∑ u ∈ blocks, (labels u ∩ W).card) = 40)
    (hpairs : (∑ u ∈ blocks, Nat.choose (labels u ∩ W).card 2) = 12) : False := by
  have hh := union_formula_at_most_two blocks W labels hsize
  have hle := card_le_card (filter_subset (fun u => (labels u ∩ W).Nonempty) blocks)
  rw [hinc, hpairs] at hh
  omega

/-- C4 obstruction with the point and pair moments expressed as actual
occurrence sets, not supplied as sums of label sizes. -/
theorem c4_incidence_obstruction (blocks : Finset B) (W : Finset P)
    (labels : B → Finset P) (hb : blocks.card = 27) (hW : W.card = 4)
    (hsize : ∀ u ∈ blocks, (labels u ∩ W).card ≤ 2)
    (hpoint : ∀ p ∈ W, (blocks.filter (fun u => p ∈ labels u)).card = 10)
    (hpair : (∑ pair ∈ W.powersetCard 2,
      (blocks.filter (fun u => pair ⊆ labels u)).card) = 12) : False := by
  apply c4_moment_obstruction blocks W labels hb hsize
  · rw [incidence_double_count]
    calc
      _ = ∑ _p ∈ W, 10 := sum_congr rfl hpoint
      _ = 40 := by simp [hW]
  · rw [pair_incidence_double_count]
    exact hpair

/-- A label inducing maximum degree one in a complete bipartite graph
cannot meet both parts in more than two vertices. -/
theorem mixed_bipartite_label_card_le_two (G : SimpleGraph P)
    (A C S : Finset P) (hsub : S ⊆ A ∪ C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → y = z)
    (a c : P) (ha : a ∈ S) (haA : a ∈ A) (hc : c ∈ S) (hcC : c ∈ C) :
    S.card ≤ 2 := by
  have hs : S ⊆ ({a, c} : Finset P) := by
    intro x hx
    rcases mem_union.mp (hsub hx) with hxA | hxC
    · have he : x = a := hmatching c hc x hx a ha
        (hedges x hxA c hcC).symm (hedges a haA c hcC).symm
      simp [he]
    · have he : x = c := hmatching a ha x hx c hc
        (hedges a haA x hxC) (hedges a haA c hcC)
      simp [he]
  have hh := card_le_card hs
  have ht : ({a, c} : Finset P).card ≤ 2 := by
    calc
      _ ≤ ({c} : Finset P).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  exact hh.trans ht

/-- In a K2,3 label, three vertices must be exactly the large part. -/
theorem k23_three_label_is_large_part (G : SimpleGraph P)
    (A C S : Finset P) (hA : A.card = 2) (hC : C.card = 3)
    (hsub : S ⊆ A ∪ C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → y = z)
    (hS : S.card = 3) : S = C := by
  have hnotA : ¬ S ⊆ A := by
    intro hs
    have hh := card_le_card hs
    omega
  obtain ⟨c, hc, hcA⟩ := not_subset.mp hnotA
  have hcC : c ∈ C := (mem_union.mp (hsub hc)).resolve_left hcA
  have hsC : S ⊆ C := by
    intro x hx
    by_contra hxC
    have hxA : x ∈ A := (mem_union.mp (hsub hx)).resolve_right hxC
    have hh := mixed_bipartite_label_card_le_two G A C S hsub hedges hmatching
      x c hx hxA hc hcC
    omega
  exact eq_of_subset_of_card_le hsC (by omega)

/-- All matching labels of K2,3 have size at most three. -/
theorem k23_label_card_le_three (G : SimpleGraph P)
    (A C S : Finset P) (hA : A.card = 2) (hC : C.card = 3)
    (hsub : S ⊆ A ∪ C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → y = z) : S.card ≤ 3 := by
  by_contra hn
  have hnotA : ¬ S ⊆ A := by
    intro hs
    have hh := card_le_card hs
    omega
  have hnotC : ¬ S ⊆ C := by
    intro hs
    have hh := card_le_card hs
    omega
  obtain ⟨c, hc, hcA⟩ := not_subset.mp hnotA
  obtain ⟨a, ha, haC⟩ := not_subset.mp hnotC
  have hcC := (mem_union.mp (hsub hc)).resolve_left hcA
  have haA := (mem_union.mp (hsub ha)).resolve_right haC
  have hh := mixed_bipartite_label_card_le_two G A C S hsub hedges hmatching
    a c ha haA hc hcC
  omega

/-- K2,3 plus an isolated point is impossible under its actual incidence
counts and the label matching law. `blocks` are precisely the twelve
labels through the isolated point; `A ∪ C` are its five other points. -/
theorem k23_isolated_obstruction (G : SimpleGraph P)
    (blocks : Finset B) (A C : Finset P) (labels : B → Finset P)
    (hb : blocks.card = 12) (hA : A.card = 2) (hC : C.card = 3)
    (hdisj : Disjoint A C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ u ∈ blocks, ∀ x ∈ labels u, ∀ y ∈ labels u, ∀ z ∈ labels u,
      G.Adj x y → G.Adj x z → y = z)
    (hpoint : ∀ p ∈ A ∪ C, (blocks.filter (fun u => p ∈ labels u)).card = 6)
    (hpair : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
      (blocks.filter (fun u => p ∈ labels u ∧ q ∈ labels u)).card ≤ 4) : False := by
  have hsize : ∀ u ∈ blocks, (labels u ∩ (A ∪ C)).card ≤ 3 := by
    intro u hu
    apply k23_label_card_le_three G A C (labels u ∩ (A ∪ C)) hA hC
      inter_subset_right hedges
    intro x hx y hy z hz
    exact hmatching u hu x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  have hfive : (A ∪ C).card = 5 := by rw [card_union_of_disjoint hdisj, hA, hC]
  have hcap := isolated_point_capacity blocks (A ∪ C) labels hb hfive hpoint hsize
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  have hsub : blocks.filter (fun u => (labels u ∩ (A ∪ C)).card = 3) ⊆
      blocks.filter (fun u => p ∈ labels u ∧ q ∈ labels u) := by
    intro u hu
    obtain ⟨hub, hthree⟩ := mem_filter.mp hu
    have heq : labels u ∩ (A ∪ C) = C := by
      apply k23_three_label_is_large_part G A C (labels u ∩ (A ∪ C)) hA hC
        inter_subset_right hedges
      · intro x hx y hy z hz
        exact hmatching u hub x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
      · exact hthree
    apply mem_filter.mpr
    refine ⟨hub, ?_, ?_⟩
    · have hh : p ∈ labels u ∩ (A ∪ C) := by rw [heq]; exact hp
      exact (mem_inter.mp hh).1
    · have hh : q ∈ labels u ∩ (A ∪ C) := by rw [heq]; exact hq
      exact (mem_inter.mp hh).1
  have hh := card_le_card hsub
  have hh' := hpair p hp q hq hne
  omega

/-- A matching label in a complete bipartite graph with two vertices in
each part has size at most two: the graph-theoretic input for C4. -/
theorem k22_label_card_le_two (G : SimpleGraph P)
    (A C S : Finset P) (hA : A.card = 2) (hC : C.card = 2)
    (hsub : S ⊆ A ∪ C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → y = z) : S.card ≤ 2 := by
  by_contra hn
  have hnotA : ¬ S ⊆ A := by
    intro hs
    have hh := card_le_card hs
    omega
  have hnotC : ¬ S ⊆ C := by
    intro hs
    have hh := card_le_card hs
    omega
  obtain ⟨c, hc, hcA⟩ := not_subset.mp hnotA
  obtain ⟨a, ha, haC⟩ := not_subset.mp hnotC
  have hcC := (mem_union.mp (hsub hc)).resolve_left hcA
  have haA := (mem_union.mp (hsub ha)).resolve_right haC
  have hh := mixed_bipartite_label_card_le_two G A C S hsub hedges hmatching
    a c ha haA hc hcC
  omega

/-- The C4 graph and matching law supply the intersection-size bound;
the occurrence identities are the explicit remaining SRG boundary. -/
theorem c4_component_obstruction (G : SimpleGraph P)
    (blocks : Finset B) (A C : Finset P) (labels : B → Finset P)
    (hb : blocks.card = 27) (hA : A.card = 2) (hC : C.card = 2)
    (hdisj : Disjoint A C)
    (hedges : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (hmatching : ∀ u ∈ blocks, ∀ x ∈ labels u, ∀ y ∈ labels u, ∀ z ∈ labels u,
      G.Adj x y → G.Adj x z → y = z)
    (hpoint : ∀ p ∈ A ∪ C, (blocks.filter (fun u => p ∈ labels u)).card = 10)
    (hpair : (∑ pair ∈ (A ∪ C).powersetCard 2,
      (blocks.filter (fun u => pair ⊆ labels u)).card) = 12) : False := by
  have hfour : (A ∪ C).card = 4 := by rw [card_union_of_disjoint hdisj, hA, hC]
  apply c4_incidence_obstruction blocks (A ∪ C) labels hb hfour
  · intro u hu
    apply k22_label_card_le_two G A C (labels u ∩ (A ∪ C)) hA hC
      inter_subset_right hedges
    intro x hx y hy z hz
    exact hmatching u hu x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  · exact hpoint
  · exact hpair

/-- The C5 edge-capacity argument on actual finite label and edge sets.
The structural C5 fact that every allowed triple contains an edge is
explicitly `htriple`; its separate graph proof is not hidden here. -/
theorem c5_edge_capacity_obstruction (blocks : Finset B) (cycle : Finset P)
    (edges : Finset (Finset P)) (labels : B → Finset P)
    (hb : blocks.card = 12) (hc : cycle.card = 5) (he : edges.card = 5)
    (hpoint : ∀ p ∈ cycle, (blocks.filter (fun u => p ∈ labels u)).card = 6)
    (hsize : ∀ u ∈ blocks, (labels u ∩ cycle).card ≤ 3)
    (hedge : ∀ e ∈ edges, (blocks.filter (fun u => e ⊆ labels u)).card ≤ 1)
    (htriple : ∀ u ∈ blocks, (labels u ∩ cycle).card = 3 →
      ∃ e ∈ edges, e ⊆ labels u) : False := by
  have hcap := isolated_point_capacity blocks cycle labels hb hc hpoint hsize
  let fibres := fun e : Finset P => blocks.filter (fun u => e ⊆ labels u)
  have hsub : blocks.filter (fun u => (labels u ∩ cycle).card = 3) ⊆
      edges.biUnion fibres := by
    intro u hu
    obtain ⟨hub, hthree⟩ := mem_filter.mp hu
    obtain ⟨e, he, heu⟩ := htriple u hub hthree
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hub, heu⟩⟩
  have hbound : (edges.biUnion fibres).card ≤ 5 := by
    calc
      _ ≤ ∑ e ∈ edges, (fibres e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ edges, 1 := sum_le_sum hedge
      _ = 5 := by simp [he]
  have hh := (card_le_card hsub).trans hbound
  omega

/-- Cut counting for a two-regular graph on a finite vertex set. The
internal-degree bound is on actual neighbour intersections. -/
theorem regular_two_cut_bound (G : SimpleGraph P) [DecidableRel G.Adj]
    (cycle S : Finset P) (hS : S ⊆ cycle)
    (hdegree : ∀ v ∈ cycle, (cycle.filter (fun w => G.Adj v w)).card = 2)
    (k : ℕ) (hk : k ≤ 2)
    (hinside : ∀ v ∈ S,
      ((cycle.filter (fun w => G.Adj v w)) ∩ S).card ≤ k) :
    S.card * (2 - k) ≤ (cycle.card - S.card) * 2 := by
  let nbr := fun v => cycle.filter (fun w => G.Adj v w)
  let outside := cycle \ S
  have hcross : ∀ v ∈ S, 2 - k ≤ (nbr v ∩ outside).card := by
    intro v hv
    have hd := hdegree v (hS hv)
    have hi := hinside v hv
    change (nbr v ∩ S).card ≤ k at hi
    have he : nbr v ∩ outside = nbr v \ S := by
      ext w
      simp [nbr, outside, and_assoc, and_left_comm]
    have hh := card_sdiff_add_card_inter (nbr v) S
    change (nbr v).card = 2 at hd
    rw [he]
    omega
  have hright : ∀ w ∈ outside,
      (S.filter (fun v => w ∈ nbr v)).card ≤ 2 := by
    intro w hw
    have hwc : w ∈ cycle := (mem_sdiff.mp hw).1
    have hs : S.filter (fun v => w ∈ nbr v) ⊆ nbr w := by
      intro v hv
      obtain ⟨hvS, hvn⟩ := mem_filter.mp hv
      have hadj : G.Adj v w := (mem_filter.mp hvn).2
      exact mem_filter.mpr ⟨hS hvS, hadj.symm⟩
    have hh := card_le_card hs
    have hd := hdegree w hwc
    exact hh.trans_eq hd
  calc
    S.card * (2 - k) = ∑ _v ∈ S, (2 - k) := by simp
    _ ≤ ∑ v ∈ S, (nbr v ∩ outside).card := sum_le_sum hcross
    _ = ∑ w ∈ outside, (S.filter (fun v => w ∈ nbr v)).card :=
      incidence_double_count S outside nbr
    _ ≤ ∑ _w ∈ outside, 2 := sum_le_sum hright
    _ = (cycle.card - S.card) * 2 := by simp [outside, card_sdiff_of_subset hS]

/-- On a five-vertex two-regular graph, a matching label has at most
three vertices. No subsets of the cycle are enumerated. -/
theorem c5_matching_label_card_le_three (G : SimpleGraph P) [DecidableRel G.Adj]
    (cycle S : Finset P) (hc : cycle.card = 5) (hS : S ⊆ cycle)
    (hdegree : ∀ v ∈ cycle, (cycle.filter (fun w => G.Adj v w)).card = 2)
    (hmatching : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → y = z) : S.card ≤ 3 := by
  have hi : ∀ v ∈ S, ((cycle.filter (fun w => G.Adj v w)) ∩ S).card ≤ 1 := by
    intro v hv
    rw [card_le_one]
    intro x hx y hy
    have hxx := mem_inter.mp hx
    have hyy := mem_inter.mp hy
    exact hmatching v hv x hxx.2 y hyy.2 (mem_filter.mp hxx.1).2 (mem_filter.mp hyy.1).2
  have hh := regular_two_cut_bound G cycle S hS hdegree 1 (by omega) hi
  rw [hc] at hh
  omega

/-- Every three-vertex subset of a five-vertex two-regular graph contains
an edge, by a cut count: an independent triple would send six edges to
two vertices of total degree four. -/
theorem c5_triple_contains_edge (G : SimpleGraph P) [DecidableRel G.Adj]
    (cycle S : Finset P) (hc : cycle.card = 5) (hS : S ⊆ cycle)
    (hdegree : ∀ v ∈ cycle, (cycle.filter (fun w => G.Adj v w)).card = 2)
    (hthree : S.card = 3) : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  by_contra hno
  push Not at hno
  have hi : ∀ v ∈ S, ((cycle.filter (fun w => G.Adj v w)) ∩ S).card ≤ 0 := by
    intro v hv
    have he : (cycle.filter (fun w => G.Adj v w)) ∩ S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      have hh := mem_inter.mp hw
      exact hno v hv w hh.2 (mem_filter.mp hh.1).2
    rw [he]
    simp
  have hh := regular_two_cut_bound G cycle S hS hdegree 0 (by omega) hi
  rw [hc, hthree] at hh
  norm_num at hh

/-- Full C5 capacity argument from its finite graph geometry and the
occurrence counts. The five-edge representation and the SRG-derived
point/edge coverages are explicit inputs. -/
theorem c5_isolated_obstruction (G : SimpleGraph P) [DecidableRel G.Adj]
    (blocks : Finset B) (cycle : Finset P) (edges : Finset (Finset P))
    (labels : B → Finset P) (hb : blocks.card = 12)
    (hc : cycle.card = 5) (he : edges.card = 5)
    (hdegree : ∀ v ∈ cycle, (cycle.filter (fun w => G.Adj v w)).card = 2)
    (hrep : ∀ x ∈ cycle, ∀ y ∈ cycle, G.Adj x y → ({x,y} : Finset P) ∈ edges)
    (hmatching : ∀ u ∈ blocks, ∀ x ∈ labels u, ∀ y ∈ labels u, ∀ z ∈ labels u,
      G.Adj x y → G.Adj x z → y = z)
    (hpoint : ∀ p ∈ cycle, (blocks.filter (fun u => p ∈ labels u)).card = 6)
    (hedge : ∀ e ∈ edges, (blocks.filter (fun u => e ⊆ labels u)).card ≤ 1) : False := by
  apply c5_edge_capacity_obstruction blocks cycle edges labels hb hc he hpoint
  · intro u hu
    apply c5_matching_label_card_le_three G cycle (labels u ∩ cycle) hc
      inter_subset_right hdegree
    intro x hx y hy z hz
    exact hmatching u hu x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  · exact hedge
  · intro u hu hthree
    obtain ⟨x, hx, y, hy, hxy⟩ := c5_triple_contains_edge G cycle
      (labels u ∩ cycle) hc inter_subset_right hdegree hthree
    refine ⟨{x,y}, hrep x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy, ?_⟩
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (mem_inter.mp hx).1
    · exact (mem_inter.mp hy).1

end FloodNewSkeleton
