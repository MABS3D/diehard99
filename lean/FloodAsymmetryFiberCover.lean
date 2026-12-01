/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import FloodAsymmetryRootFrame
import FloodNewF1
import Mathlib
import FloodAsymmetryRankReduction
import Mathlib.Combinatorics.SimpleGraph.Clique

section

/-!
# The exterior when the fibre pairings follow the fan pairs

Regroup the exterior by the two fan-pair indices of its labels. A
compatibility condition on the fibre matchings makes each group a square
and forces a perfect matching between any two disjoint group pairs.
-/

namespace FloodAsymmetryFiberCover

open Finset FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryRootCount FloodAsymmetryRootFrame

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private abbrev mate := (fanPairing G hG z).partner
private abbrev coords := fanCoords G hG z

/-- The index of the pair containing a fan vertex. -/
def fanGroup (a : Fan G z) : Fin 7 := ((coords G z hG).symm a).1

@[simp] theorem fanGroup_coords (i : Fin 7) (b : Bool) :
    fanGroup G z hG (coords G z hG (i, b)) = i := by
  simp only [fanGroup, Equiv.symm_apply_apply]

@[simp] theorem fanGroup_mate (a : Fan G z) :
    fanGroup G z hG (mate G z hG a) = fanGroup G z hG a := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (coords G z hG).surjective a
  have hFlip : mate G z hG (coords G z hG (i, b)) = coords G z hG (i, !b) :=
    fanCoords_partner G hG z i b
  rw [hFlip]
  simp only [fanGroup_coords]

private theorem not_eq_of_ne_bool {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

theorem eq_or_mate_of_fanGroup_eq {a b : Fan G z}
    (h : fanGroup G z hG a = fanGroup G z hG b) : b = a ∨ b = mate G z hG a := by
  obtain ⟨⟨i, u⟩, rfl⟩ := (coords G z hG).surjective a
  obtain ⟨⟨j, v⟩, rfl⟩ := (coords G z hG).surjective b
  simp only [fanGroup_coords] at h
  subst j
  by_cases hBit : u = v
  · exact Or.inl (congrArg (fun s => coords G z hG (i, s)) hBit.symm)
  · right
    have hFlip : mate G z hG (coords G z hG (i, u)) = coords G z hG (i, !u) :=
      fanCoords_partner G hG z i u
    rw [hFlip, not_eq_of_ne_bool hBit]

theorem ne_group_of_labels (x : Outer G z) {a b : Fan G z}
    (ha : a ∈ labelsAt G z x.val) (hb : b ∈ labelsAt G z x.val) (hne : a ≠ b) :
    fanGroup G z hG a ≠ fanGroup G z hG b := by
  intro he
  rcases eq_or_mate_of_fanGroup_eq G z hG he with h | h
  · exact hne h.symm
  · exact labelsAt_nonadj G z hG x ha hb hne ((fanPairing_adj G hG z a b).mpr h.symm)

/-- The two pair indices used by an exterior vertex. -/
def labelGroups (x : Outer G z) : Finset (Fin 7) :=
  (labelsAt G z x.val).image (fanGroup G z hG)

theorem card_labelGroups (x : Outer G z) : (labelGroups G z hG x).card = 2 := by
  rw [labelGroups, Finset.card_image_of_injOn]
  · exact card_labelsAt G z hG x
  · intro a ha b hb he
    by_contra hne
    exact ne_group_of_labels G z hG x ha hb hne he

private theorem exists_vertex_of_labels (a b : Fan G z)
    (hab : fanGroup G z hG a ≠ fanGroup G z hG b) :
    ∃ x : Outer G z, labelsAt G z x.val = {a, b} := by
  apply exists_outer_with_labels G z hG a b
  · exact fun he => hab (congrArg (fanGroup G z hG) he)
  · intro hAdj
    rw [← (fanPairing_adj G hG z a b).mp hAdj] at hab
    exact hab (fanGroup_mate G z hG a).symm

private def vertexOfLabels (a b : Fan G z) (hab : fanGroup G z hG a ≠ fanGroup G z hG b) :
    Outer G z := (exists_vertex_of_labels G z hG a b hab).choose

private theorem labelsAt_vertexOfLabels (a b : Fan G z)
    (hab : fanGroup G z hG a ≠ fanGroup G z hG b) :
    labelsAt G z (vertexOfLabels G z hG a b hab).val = {a, b} :=
  (exists_vertex_of_labels G z hG a b hab).choose_spec

private def squareVertex (i j : Fin 7) (hij : i ≠ j) (u v : Bool) : Outer G z :=
  vertexOfLabels G z hG (coords G z hG (i, u)) (coords G z hG (j, v))
    (by simpa only [fanGroup_coords] using hij)

private theorem labelsAt_squareVertex (i j : Fin 7) (hij : i ≠ j) (u v : Bool) :
    labelsAt G z (squareVertex G z hG i j hij u v).val =
      {coords G z hG (i, u), coords G z hG (j, v)} :=
  labelsAt_vertexOfLabels G z hG _ _ _

private theorem labelGroups_squareVertex (i j : Fin 7) (hij : i ≠ j) (u v : Bool) :
    labelGroups G z hG (squareVertex G z hG i j hij u v) = {i, j} := by
  simp only [labelGroups, labelsAt_squareVertex, Finset.image_insert, Finset.image_singleton, fanGroup_coords]

private theorem exists_square_coords (i j : Fin 7) (hij : i ≠ j) (x : Outer G z)
    (hx : labelGroups G z hG x = {i, j}) :
    ∃ u v : Bool, squareVertex G z hG i j hij u v = x := by
  have hi : i ∈ labelGroups G z hG x := by simp [hx]
  have hj : j ∈ labelGroups G z hG x := by simp [hx]
  obtain ⟨a, ha, hA⟩ := Finset.mem_image.mp hi
  obtain ⟨b, hb, hB⟩ := Finset.mem_image.mp hj
  have hab : a ≠ b := fun h => hij (hA.symm.trans (h ▸ hB))
  let u := ((coords G z hG).symm a).2
  let v := ((coords G z hG).symm b).2
  have heA : coords G z hG (i, u) = a := by
    rw [show (i, u) = (coords G z hG).symm a from Prod.ext hA.symm rfl, Equiv.apply_symm_apply]
  have heB : coords G z hG (j, v) = b := by
    rw [show (j, v) = (coords G z hG).symm b from Prod.ext hB.symm rfl, Equiv.apply_symm_apply]
  refine ⟨u, v, labelsAt_injective G z hG ?_⟩
  change labelsAt G z (squareVertex G z hG i j hij u v).val = labelsAt G z x.val
  rw [labelsAt_squareVertex, heA, heB]
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, ha, hb]
  · rw [card_labelsAt G z hG x, Finset.card_pair hab]

private theorem square_injective (i j : Fin 7) (hij : i ≠ j) :
    Function.Injective (fun p : Bool × Bool => squareVertex G z hG i j hij p.1 p.2) := by
  intro p q he
  have hLabel := congrArg (fun x : Outer G z => labelsAt G z x.val) he
  rw [labelsAt_squareVertex, labelsAt_squareVertex] at hLabel
  have ha : coords G z hG (i, p.1) ∈
      ({coords G z hG (i, q.1), coords G z hG (j, q.2)} : Finset (Fan G z)) := by
    rw [← hLabel]
    simp
  have hb : coords G z hG (j, p.2) ∈
      ({coords G z hG (i, q.1), coords G z hG (j, q.2)} : Finset (Fan G z)) := by
    rw [← hLabel]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hFirst := (coords G z hG).injective
    (ha.resolve_right (fun h => hij (congrArg Prod.fst ((coords G z hG).injective h))))
  have hSecond := (coords G z hG).injective
    (hb.resolve_left (fun h => hij.symm (congrArg Prod.fst ((coords G z hG).injective h))))
  have hu := congrArg Prod.snd hFirst
  have hv := congrArg Prod.snd hSecond
  exact Prod.ext hu hv

/-- The exterior vertices on one unordered pair of fan groups. -/
def block (I : Finset (Fin 7)) : Finset (Outer G z) :=
  univ.filter (fun x => labelGroups G z hG x = I)

@[simp] theorem mem_block (I : Finset (Fin 7)) (x : Outer G z) :
    x ∈ block G z hG I ↔ labelGroups G z hG x = I := by
  simp [block]

theorem card_block {I : Finset (Fin 7)} (hI : I.card = 2) :
    (block G z hG I).card = 4 := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  let f (p : Bool × Bool) := squareVertex G z hG i j hij p.1 p.2
  have hImage : (univ.image f) = block G z hG {i, j} := by
    ext x
    rw [Finset.mem_image, mem_block]
    constructor
    · rintro ⟨p, _, rfl⟩
      exact labelGroups_squareVertex G z hG i j hij p.1 p.2
    · intro hx
      obtain ⟨u, v, he⟩ := exists_square_coords G z hG i j hij x hx
      exact ⟨(u, v), Finset.mem_univ _, he⟩
  rw [← hImage, Finset.card_image_of_injective _ (square_injective G z hG i j hij)]
  simp [Fintype.card_prod]

/-- Pair labels in the complement of a given set of fan groups. -/
def disjointGroupPairs (I : Finset (Fin 7)) : Finset (Finset (Fin 7)) :=
  ((univ : Finset (Fin 7)) \ I).powersetCard 2

theorem mem_disjointGroupPairs (I J : Finset (Fin 7)) :
    J ∈ disjointGroupPairs I ↔ J.card = 2 ∧ Disjoint J I := by
  simp [disjointGroupPairs, Finset.mem_powersetCard, Finset.subset_sdiff, and_comm]

theorem card_disjointGroupPairs (I : Finset (Fin 7)) :
    (disjointGroupPairs I).card = (7 - I.card).choose 2 := by
  rw [disjointGroupPairs, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

/-- Vertices whose two group indices avoid the given index set. -/
def disjointExterior (I : Finset (Fin 7)) : Finset (Outer G z) :=
  univ.filter (fun x => Disjoint (labelGroups G z hG x) I)

theorem disjointExterior_eq_biUnion (I : Finset (Fin 7)) :
    (disjointGroupPairs I).biUnion (block G z hG) = disjointExterior G z hG I := by
  ext x
  simp only [Finset.mem_biUnion, mem_block, disjointExterior, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ((mem_disjointGroupPairs I _).mp hJ).2
  · intro hx
    exact ⟨labelGroups G z hG x, (mem_disjointGroupPairs I _).mpr
      ⟨card_labelGroups G z hG x, hx⟩, rfl⟩

theorem blocks_pairwiseDisjoint (indices : Set (Finset (Fin 7))) :
    indices.PairwiseDisjoint (block G z hG) := by
  intro J _ K _ hne
  exact Finset.disjoint_left.mpr (fun x hx hy =>
    hne (((mem_block G z hG J x).mp hx).symm.trans ((mem_block G z hG K x).mp hy)))

theorem card_disjointExterior_eq (I : Finset (Fin 7)) :
    (disjointExterior G z hG I).card = 4 * (7 - I.card).choose 2 := by
  let base := disjointGroupPairs I
  rw [← disjointExterior_eq_biUnion G z hG I,
    Finset.card_biUnion (blocks_pairwiseDisjoint G z hG (base : Set (Finset (Fin 7))))]
  calc
    _ = ∑ _ ∈ base, (4 : ℕ) := Finset.sum_congr rfl (fun J hJ =>
      card_block G z hG (Finset.mem_powersetCard.mp hJ).2)
    _ = _ := by simp [base, card_disjointGroupPairs, Nat.mul_comm]

theorem card_disjointExterior {I : Finset (Fin 7)} (hI : I.card = 2) :
    (disjointExterior G z hG I).card = 40 := by
  norm_num [card_disjointExterior_eq, hI, Nat.choose_two_right]

/-- The matching through a fixed fan label pairs the other labels with their mates. -/
def FollowsFanPairs : Prop :=
  ∀ {x y : Outer G z} {a b : Fan G z},
    labelsAt G z x.val = {a, b} → labelsAt G z y.val = {a, mate G z hG b} →
      G.Adj x.val y.val

/-- The expected label pairings hold on a single block. -/
def FollowsFanPairsInBlock (I : Finset (Fin 7)) : Prop :=
  ∀ {x y : Outer G z} {a b : Fan G z}, x ∈ block G z hG I →
    labelsAt G z x.val = {a, b} → labelsAt G z y.val = {a, mate G z hG b} → G.Adj x.val y.val

theorem FollowsFanPairs.inBlock (hM : FollowsFanPairs G z hG) (I : Finset (Fin 7)) :
    FollowsFanPairsInBlock G z hG I := fun _ hx hy => hM hx hy

/-- Residual neighbours regarded as exterior vertices. -/
def residualExterior (x : Outer G z) : Finset (Outer G z) :=
  (residualNeighbors G z x.val).subtype (· ∈ exterior G z)

@[simp] theorem mem_residualExterior (x y : Outer G z) :
    y ∈ residualExterior G z x ↔ y.val ∈ residualNeighbors G z x.val :=
  Finset.mem_subtype

include hG in
theorem card_residualExterior (x : Outer G z) : (residualExterior G z x).card = 10 := by
  have hOut := (mem_exterior G).mp x.property
  have hFilter : ((residualNeighbors G z x.val).filter (· ∈ exterior G z)) =
      residualNeighbors G z x.val := by
    ext y
    refine ⟨fun hy => (Finset.mem_filter.mp hy).1, fun hy => Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    obtain ⟨hxy, hzy, _⟩ := (mem_residualNeighbors G).mp hy
    exact (mem_exterior G).mpr ⟨fun he => hOut.2 (he ▸ hxy.symm), hzy⟩
  rw [residualExterior, Finset.card_subtype, hFilter]
  exact residualNeighbors_card G hG hOut.1 hOut.2

include hG in
private theorem commons_eq_pair_of_nonadj {x y a b : V} (hxy : x ≠ y) (hNot : ¬ G.Adj x y)
    (hab : a ≠ b) (ha : a ∈ commons G x y) (hb : b ∈ commons G x y) :
    commons G x y = {a, b} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · simp [Finset.insert_subset_iff, ha, hb]
  · rw [commons_card, hG.of_not_adj hxy hNot, Finset.card_pair hab]

include hG in
theorem exists_other_label (x : Outer G z) (a : Fan G z) (ha : a ∈ labelsAt G z x.val) :
    ∃ b : Fan G z, a ≠ b ∧ labelsAt G z x.val = {a, b} := by
  obtain ⟨b, c, hbc, hPair⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG x)
  rw [hPair] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨c, hbc, hPair⟩
  · exact ⟨b, hbc.symm, by simpa only [Finset.pair_comm] using hPair⟩

private theorem label_mem_commons {x : Outer G z} {a : Fan G z}
    (ha : a ∈ labelsAt G z x.val) : a.val ∈ commons G z x.val :=
  (mem_commons G).mpr ⟨fan_adj G a, (mem_labelsAt G z x.val a).mp ha⟩

/-- Residual adjacency from an intact block uses disjoint pairs of fan groups. -/
theorem residual_groups_disjoint_of_follows_inBlock {I : Finset (Fin 7)}
    (hM : FollowsFanPairsInBlock G z hG I) {x y : Outer G z}
    (hx : x ∈ block G z hG I) (hy : y ∈ residualExterior G z x) :
    Disjoint (labelGroups G z hG x) (labelGroups G z hG y) := by
  have ⟨hxy, _, hDis⟩ := (mem_residualNeighbors G).mp ((mem_residualExterior G z x y).mp hy)
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, ha, hA⟩ := Finset.mem_image.mp hi
  obtain ⟨c, hc, hC⟩ := Finset.mem_image.mp hj
  rcases eq_or_mate_of_fanGroup_eq G z hG (hA.trans hC.symm) with he | he
  · subst c
    exact Finset.disjoint_left.mp hDis (label_mem_commons G z ha) (label_mem_commons G z hc)
  · subst c
    obtain ⟨b, hab, hPair⟩ := exists_other_label G z hG x a ha
    have hb : b ∈ labelsAt G z x.val := by simp [hPair]
    have hAB := ne_group_of_labels G z hG x ha hb hab
    let a' := mate G z hG a
    have hBA' : fanGroup G z hG b ≠ fanGroup G z hG a' := by
      simpa only [a', fanGroup_mate] using hAB.symm
    let w := vertexOfLabels G z hG b a' hBA'
    have hW : labelsAt G z w.val = {b, a'} := labelsAt_vertexOfLabels G z hG b a' hBA'
    have hXW : G.Adj x.val w.val := hM (a := b) (b := a) hx
      (by simpa only [Finset.pair_comm] using hPair) hW
    have hMate : G.Adj a.val a'.val := (fanPairing_adj G hG z a a').mpr rfl
    have hNoAdj : ¬ G.Adj x.val a'.val := by
      intro hAdj
      exact labelsAt_nonadj G z hG x ha ((mem_labelsAt G z x.val a').mpr hAdj)
        ((fanPairing G hG z).ne_self a).symm hMate
    have hXne : x.val ≠ a'.val := fun h =>
      ((mem_exterior G).mp x.property).2 (h.symm ▸ fan_adj G a')
    have hAW : a.val ≠ w.val := fun h =>
      ((mem_exterior G).mp w.property).2 (h ▸ fan_adj G a)
    have hCommons : commons G x.val a'.val = {a.val, w.val} :=
      commons_eq_pair_of_nonadj G hG hXne hNoAdj hAW
        ((mem_commons G).mpr ⟨(mem_labelsAt G z x.val a).mp ha, hMate.symm⟩)
        ((mem_commons G).mpr ⟨hXW, ((mem_labelsAt G z w.val a').mp (by simp [hW])).symm⟩)
    have hY : y.val ∈ commons G x.val a'.val :=
      (mem_commons G).mpr ⟨hxy, ((mem_labelsAt G z y.val a').mp hc).symm⟩
    rw [hCommons] at hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with h | h
    · exact ((mem_exterior G).mp y.property).2 (h.symm ▸ fan_adj G a)
    · have hBY : b ∈ labelsAt G z y.val := by rw [h]; simp [hW]
      exact Finset.disjoint_left.mp hDis (label_mem_commons G z hb) (label_mem_commons G z hBY)

/-- Residual adjacency in the canonical case uses disjoint pairs of fan groups. -/
theorem residual_groups_disjoint (hM : FollowsFanPairs G z hG)
    {x y : Outer G z} (hy : y ∈ residualExterior G z x) :
    Disjoint (labelGroups G z hG x) (labelGroups G z hG y) :=
  residual_groups_disjoint_of_follows_inBlock G z hG
    (hM.inBlock G z hG (labelGroups G z hG x)) ((mem_block G z hG _ x).mpr rfl) hy

theorem residualExterior_of_adj_disjoint {x y : Outer G z} (hAdj : G.Adj x.val y.val)
    (hDis : Disjoint (labelGroups G z hG x) (labelGroups G z hG y)) :
    y ∈ residualExterior G z x := by
  apply (mem_residualExterior G z x y).mpr
  refine (mem_residualNeighbors G).mpr ⟨hAdj, ((mem_exterior G).mp y.property).2, ?_⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  let b : Fan G z := ⟨a, (SimpleGraph.mem_neighborFinset G z a).mpr ((mem_commons G).mp ha).1⟩
  have hX := (mem_labelsAt G z x.val b).mpr ((mem_commons G).mp ha).2
  have hY := (mem_labelsAt G z y.val b).mpr ((mem_commons G).mp hb).2
  exact Finset.disjoint_left.mp hDis (Finset.mem_image_of_mem _ hX) (Finset.mem_image_of_mem _ hY)

/-- An exterior edge joins either equal group pairs or disjoint group pairs. -/
theorem adj_eq_or_disjoint_groups (hM : FollowsFanPairs G z hG)
    {x y : Outer G z} (hAdj : G.Adj x.val y.val) :
    labelGroups G z hG x = labelGroups G z hG y ∨
      Disjoint (labelGroups G z hG x) (labelGroups G z hG y) := by
  classical
  by_cases hDis : Disjoint (commons G z x.val) (commons G z y.val)
  · right
    exact residual_groups_disjoint G z hG hM ((mem_residualExterior G z x y).mpr
      ((mem_residualNeighbors G).mpr ⟨hAdj, ((mem_exterior G).mp y.property).2, hDis⟩))
  · left
    have hShared : ∃ a, a ∈ commons G z x.val ∧ a ∈ commons G z y.val := by
      by_contra h
      exact hDis (Finset.disjoint_left.mpr (fun a ha hb => h ⟨a, ha, hb⟩))
    obtain ⟨v, hv, hy⟩ := hShared
    let a : Fan G z := ⟨v, (SimpleGraph.mem_neighborFinset G z v).mpr ((mem_commons G).mp hv).1⟩
    have ha : a ∈ labelsAt G z x.val := (mem_labelsAt G z x.val a).mpr ((mem_commons G).mp hv).2
    obtain ⟨b, hab, hPair⟩ := exists_other_label G z hG x a ha
    have hAB := ne_group_of_labels G z hG x ha (show b ∈ labelsAt G z x.val by simp [hPair]) hab
    have hAB' : fanGroup G z hG a ≠ fanGroup G z hG (mate G z hG b) := by
      simpa only [fanGroup_mate] using hAB
    let w := vertexOfLabels G z hG a (mate G z hG b) hAB'
    have hW : labelsAt G z w.val = {a, mate G z hG b} := labelsAt_vertexOfLabels G z hG a _ hAB'
    have hEq : y.val = w.val := adjacent_common_unique G hG ((mem_commons G).mp hv).2
      hAdj ((mem_commons G).mp hy).2.symm (hM hPair hW)
      ((mem_labelsAt G z w.val a).mp (by simp [hW])).symm
    rw [show y = w from Subtype.ext hEq]
    simp only [labelGroups, hPair, hW, Finset.image_insert, Finset.image_singleton, fanGroup_mate]

private theorem square_flipSecond_adj (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (u v : Bool) :
    G.Adj (squareVertex G z hG i j hij u v).val (squareVertex G z hG i j hij u (!v)).val := by
  apply hM (a := coords G z hG (i, u)) (b := coords G z hG (j, v))
  · exact (mem_block G z hG _ _).mpr (labelGroups_squareVertex G z hG i j hij u v)
  · exact labelsAt_squareVertex G z hG i j hij u v
  · rw [show mate G z hG (coords G z hG (j, v)) = coords G z hG (j, !v) from
      fanCoords_partner G hG z j v]
    exact labelsAt_squareVertex G z hG i j hij u (!v)

private theorem square_flipFirst_adj (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (u v : Bool) :
    G.Adj (squareVertex G z hG i j hij u v).val (squareVertex G z hG i j hij (!u) v).val := by
  apply hM (a := coords G z hG (j, v)) (b := coords G z hG (i, u))
  · exact (mem_block G z hG _ _).mpr (labelGroups_squareVertex G z hG i j hij u v)
  · rw [Finset.pair_comm]
    exact labelsAt_squareVertex G z hG i j hij u v
  · rw [show mate G z hG (coords G z hG (i, u)) = coords G z hG (i, !u) from
      fanCoords_partner G hG z i u, Finset.pair_comm]
    exact labelsAt_squareVertex G z hG i j hij (!u) v

private theorem square_opposite_inBlock (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (u v : Bool) :
    let s := squareVertex G z hG i j hij
    ¬ G.Adj (s u v).val (s (!u) (!v)).val ∧
      commons G (s u v).val (s (!u) (!v)).val = {(s (!u) v).val, (s u (!v)).val} := by
  let s := squareVertex G z hG i j hij
  change ¬ G.Adj (s u v).val (s (!u) (!v)).val ∧
    commons G (s u v).val (s (!u) (!v)).val = {(s (!u) v).val, (s u (!v)).val}
  have hDistinct {a b c d : Bool} (hne : a ≠ c) : (s a b).val ≠ (s c d).val := by
    intro h
    have hEq : s a b = s c d := Subtype.ext h
    have hBits : (a, b) = (c, d) := square_injective G z hG i j hij hEq
    exact hne (congrArg Prod.fst hBits)
  have hBit : u ≠ !u := by cases u <;> decide
  have hFirst := square_flipFirst_adj G z hG i j hij hM u v
  have hSecond := square_flipSecond_adj G z hG i j hij hM u v
  have hOppFirst := (square_flipSecond_adj G z hG i j hij hM (!u) v).symm
  have hOppSecond := (square_flipFirst_adj G z hG i j hij hM u (!v)).symm
  have hNot : ¬ G.Adj (s u v).val (s (!u) (!v)).val := fun he => hDistinct hBit.symm
    (adjacent_common_unique G hG he hFirst hOppFirst hSecond hOppSecond)
  exact ⟨hNot, commons_eq_pair_of_nonadj G hG (hDistinct hBit) hNot (hDistinct hBit.symm)
    ((mem_commons G).mpr ⟨hFirst, hOppFirst⟩) ((mem_commons G).mpr ⟨hSecond, hOppSecond⟩)⟩

private theorem square_adj_iff_inBlock (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (u v u' v' : Bool) :
    G.Adj (squareVertex G z hG i j hij u v).val (squareVertex G z hG i j hij u' v').val ↔
      (u = u' ∧ v ≠ v') ∨ (u ≠ u' ∧ v = v') := by
  by_cases hu : u = u'
  · subst u'
    by_cases hv : v = v'
    · subst v'; simp
    · have hAdj : G.Adj (squareVertex G z hG i j hij u v).val
          (squareVertex G z hG i j hij u v').val := by
        rw [← not_eq_of_ne_bool hv]
        exact square_flipSecond_adj G z hG i j hij hM u v
      simp [hAdj, hv]
  · by_cases hv : v = v'
    · subst v'
      have hAdj : G.Adj (squareVertex G z hG i j hij u v).val
          (squareVertex G z hG i j hij u' v).val := by
        rw [← not_eq_of_ne_bool hu]
        exact square_flipFirst_adj G z hG i j hij hM u v
      simp [hAdj, hu]
    · have hNot : ¬ G.Adj (squareVertex G z hG i j hij u v).val
          (squareVertex G z hG i j hij u' v').val := by
        rw [← not_eq_of_ne_bool hu, ← not_eq_of_ne_bool hv]
        exact (square_opposite_inBlock G z hG i j hij hM u v).1
      simp [hNot, hu, hv]

private theorem square_adj_iff (hM : FollowsFanPairs G z hG)
    (i j : Fin 7) (hij : i ≠ j) (u v u' v' : Bool) :
    G.Adj (squareVertex G z hG i j hij u v).val (squareVertex G z hG i j hij u' v').val ↔
      (u = u' ∧ v ≠ v') ∨ (u ≠ u' ∧ v = v') :=
  square_adj_iff_inBlock G z hG i j hij (FollowsFanPairs.inBlock G z hG hM _) u v u' v'

/-- Coordinates of a block using the two bits of its fan labels. -/
def blockCoords (i j : Fin 7) (hij : i ≠ j) : Bool × Bool ≃ ↥(block G z hG {i, j}) := by
  let f (p : Bool × Bool) : ↥(block G z hG {i, j}) :=
    ⟨squareVertex G z hG i j hij p.1 p.2, (mem_block G z hG _ _).mpr
      (labelGroups_squareVertex G z hG i j hij p.1 p.2)⟩
  have hInj : Function.Injective f := fun _ _ h =>
    square_injective G z hG i j hij (congrArg (fun x : ↥(block G z hG {i, j}) => x.val) h)
  have hSurj : Function.Surjective f := by
    intro x
    obtain ⟨u, v, he⟩ := exists_square_coords G z hG i j hij x.val
      ((mem_block G z hG _ _).mp x.property)
    exact ⟨(u, v), Subtype.ext he⟩
  exact Equiv.ofBijective f ⟨hInj, hSurj⟩

theorem labelsAt_blockCoords (i j : Fin 7) (hij : i ≠ j) (p : Bool × Bool) :
    labelsAt G z (blockCoords G z hG i j hij p).val.val =
      {coords G z hG (i, p.1), coords G z hG (j, p.2)} :=
  labelsAt_squareVertex G z hG i j hij p.1 p.2

theorem adj_blockCoords_iff_of_follows_inBlock (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (p q : Bool × Bool) :
    G.Adj (blockCoords G z hG i j hij p).val.val (blockCoords G z hG i j hij q).val.val ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) :=
  square_adj_iff_inBlock G z hG i j hij hM p.1 p.2 q.1 q.2

/-- The other two block vertices already exhaust the common neighbors of an opposite pair. -/
theorem commons_blockCoords_opposite_of_follows_inBlock (i j : Fin 7) (hij : i ≠ j)
    (hM : FollowsFanPairsInBlock G z hG {i, j}) (u v : Bool) :
    let e := blockCoords G z hG i j hij
    commons G (e (u, v)).val.val (e (!u, !v)).val.val =
      {(e (!u, v)).val.val, (e (u, !v)).val.val} :=
  (square_opposite_inBlock G z hG i j hij hM u v).2

theorem adj_blockCoords_iff (hM : FollowsFanPairs G z hG) (i j : Fin 7) (hij : i ≠ j) (p q : Bool × Bool) :
    G.Adj (blockCoords G z hG i j hij p).val.val (blockCoords G z hG i j hij q).val.val ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) :=
  square_adj_iff G z hG hM i j hij p.1 p.2 q.1 q.2

/-- Within a square, distinct vertices are adjacent exactly when they share a
fan label. This description is independent of the ordering of the groups. -/
theorem adj_iff_shared_label_of_same_groups (hM : FollowsFanPairs G z hG)
    (x y : Outer G z) (hSame : labelGroups G z hG x = labelGroups G z hG y) :
    G.Adj x.val y.val ↔ x ≠ y ∧ ¬Disjoint (labelsAt G z x.val) (labelsAt G z y.val) := by
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp (card_labelGroups G z hG x)
  have hx := (mem_block G z hG _ x).mpr he
  have hy := (mem_block G z hG _ y).mpr (hSame.symm.trans he)
  let e := blockCoords G z hG i j hij
  obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
  obtain ⟨q, hq⟩ := e.surjective ⟨y, hy⟩
  have hpx : (e p).val = x := congrArg Subtype.val hp
  have hqy : (e q).val = y := congrArg Subtype.val hq
  have hNe : (e p).val ≠ (e q).val ↔ p ≠ q := by
    constructor
    · intro h hpq
      exact h (congrArg (fun t => (e t).val) hpq)
    · intro h hpq
      exact h (e.injective (Subtype.ext hpq))
  have hSep : Disjoint (labelsAt G z (e p).val.val) (labelsAt G z (e q).val.val) ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    change Disjoint (labelsAt G z (blockCoords G z hG i j hij p).val.val)
      (labelsAt G z (blockCoords G z hG i j hij q).val.val) ↔ _
    rw [labelsAt_blockCoords, labelsAt_blockCoords]
    simp [Prod.ext_iff, hij, hij.symm, ne_comm]
  rw [← hpx, ← hqy, hNe, hSep]
  change G.Adj (blockCoords G z hG i j hij p).val.val (blockCoords G z hG i j hij q).val.val ↔ _
  rw [adj_blockCoords_iff G z hG hM]
  by_cases hFirst : p.1 = q.1 <;> by_cases hSecond : p.2 = q.2 <;>
    simp [Prod.ext_iff, hFirst, hSecond]

/-- A block induces the four-cycle in its two orientation bits. -/
theorem block_induces_square (hM : FollowsFanPairs G z hG) {I : Finset (Fin 7)} (hI : I.card = 2) :
    ∃ e : Bool × Bool ≃ ↥(block G z hG I), ∀ p q,
      G.Adj (e p).val.val (e q).val.val ↔
        (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  exact ⟨blockCoords G z hG i j hij, adj_blockCoords_iff G z hG hM i j hij⟩

theorem adj_of_mem_residualExterior {x y : Outer G z} (hy : y ∈ residualExterior G z x) :
    G.Adj x.val y.val := ((mem_residualNeighbors G).mp ((mem_residualExterior G z x y).mp hy)).1

include hG in
private theorem residualExterior_disjoint_of_adj_shared_label {x y : Outer G z} {a : Fan G z}
    (hAdj : G.Adj x.val y.val)
    (hx : a ∈ labelsAt G z x.val) (hy : a ∈ labelsAt G z y.val) :
    Disjoint (residualExterior G z x) (residualExterior G z y) := by
  apply Finset.disjoint_left.mpr
  intro w hwx hwy
  have he : a.val = w.val := adjacent_common_unique G hG hAdj
    ((mem_labelsAt G z x.val a).mp hx) ((mem_labelsAt G z y.val a).mp hy)
    (adj_of_mem_residualExterior G z hwx) (adj_of_mem_residualExterior G z hwy)
  exact ((mem_exterior G).mp w.property).2 (he ▸ fan_adj G a)

private theorem residualExterior_pairwiseDisjoint {I : Finset (Fin 7)}
    (hM : FollowsFanPairsInBlock G z hG I) (hI : I.card = 2) :
    (block G z hG I : Set (Outer G z)).PairwiseDisjoint (residualExterior G z) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  intro x hx y hy hne
  obtain ⟨u, v, rfl⟩ := exists_square_coords G z hG i j hij x ((mem_block G z hG _ _).mp hx)
  obtain ⟨u', v', rfl⟩ := exists_square_coords G z hG i j hij y ((mem_block G z hG _ _).mp hy)
  by_cases hu : u = u'
  · subst u'
    have hv : v ≠ v' := fun he => hne (by rw [he])
    apply residualExterior_disjoint_of_adj_shared_label G z hG (a := coords G z hG (i, u))
    · exact (square_adj_iff_inBlock G z hG i j hij hM u v u v').mpr (Or.inl ⟨rfl, hv⟩)
    · simp [labelsAt_squareVertex]
    · simp [labelsAt_squareVertex]
  · by_cases hv : v = v'
    · subst v'
      apply residualExterior_disjoint_of_adj_shared_label G z hG (a := coords G z hG (j, v))
      · exact (square_adj_iff_inBlock G z hG i j hij hM u v u' v).mpr (Or.inr ⟨hu, rfl⟩)
      · simp [labelsAt_squareVertex]
      · simp [labelsAt_squareVertex]
    · rw [← not_eq_of_ne_bool hu, ← not_eq_of_ne_bool hv]
      apply Finset.disjoint_left.mpr
      intro w hwx hwy
      have hCommon := (mem_commons G).mpr
        ⟨adj_of_mem_residualExterior G z hwx, adj_of_mem_residualExterior G z hwy⟩
      have hEq := (square_opposite_inBlock G z hG i j hij hM u v).2
      rw [hEq] at hCommon
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCommon
      have hGroups : labelGroups G z hG w = {i, j} := by
        rcases hCommon with h | h
        · rw [show w = squareVertex G z hG i j hij (!u) v from Subtype.ext h,
            labelGroups_squareVertex]
        · rw [show w = squareVertex G z hG i j hij u (!v) from Subtype.ext h,
            labelGroups_squareVertex]
      have hDis := residual_groups_disjoint_of_follows_inBlock G z hG hM hx hwx
      rw [labelGroups_squareVertex, hGroups] at hDis
      exact Finset.disjoint_left.mp hDis (show i ∈ ({i, j} : Finset (Fin 7)) by simp) (by simp)

private theorem residualExterior_biUnion_block {I : Finset (Fin 7)}
    (hM : FollowsFanPairsInBlock G z hG I) (hI : I.card = 2) :
    (block G z hG I).biUnion (residualExterior G z) = disjointExterior G z hG I := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
    have hI' := (mem_block G z hG I x).mp hx
    have hDis := (residual_groups_disjoint_of_follows_inBlock G z hG hM hx hxy).symm
    rw [hI'] at hDis
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDis⟩
  · rw [Finset.card_biUnion (residualExterior_pairwiseDisjoint G z hG hM hI),
      card_disjointExterior G z hG hI]
    rw [Finset.sum_congr rfl (fun x _ => card_residualExterior G z hG x)]
    norm_num [card_block G z hG hI]

/-- Every exterior vertex avoiding an intact block has one neighbor in it. -/
theorem existsUnique_adj_in_block_of_follows_inBlock {I : Finset (Fin 7)}
    (hM : FollowsFanPairsInBlock G z hG I) (hI : I.card = 2) (y : Outer G z)
    (hy : Disjoint (labelGroups G z hG y) I) :
    ∃! x : Outer G z, x ∈ block G z hG I ∧ G.Adj y.val x.val := by
  have hCover : y ∈ (block G z hG I).biUnion (residualExterior G z) :=
    (residualExterior_biUnion_block G z hG hM hI).symm ▸
      (show y ∈ disjointExterior G z hG I from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hCover
  refine ⟨x, ⟨hx, (adj_of_mem_residualExterior G z hxy).symm⟩, ?_⟩
  intro w hw
  by_contra hne
  have hDis := residualExterior_pairwiseDisjoint G z hG hM hI hw.1 hx hne
  have hyw : y ∈ residualExterior G z w := residualExterior_of_adj_disjoint G z hG hw.2.symm
    (by simpa only [(mem_block G z hG I w).mp hw.1] using hy.symm)
  exact Finset.disjoint_left.mp hDis hyw hxy

/-- Between disjoint group pairs the original adjacency is a perfect matching. -/
theorem existsUnique_adj_in_block (hM : FollowsFanPairs G z hG)
    {I : Finset (Fin 7)} (hI : I.card = 2) (y : Outer G z)
    (hy : Disjoint (labelGroups G z hG y) I) :
    ∃! x : Outer G z, x ∈ block G z hG I ∧ G.Adj y.val x.val :=
  existsUnique_adj_in_block_of_follows_inBlock G z hG (hM.inBlock G z hG I) hI y hy

private def matchedIn {I : Finset (Fin 7)} (hM : FollowsFanPairsInBlock G z hG I)
    (hI : I.card = 2) (y : Outer G z)
    (hy : Disjoint (labelGroups G z hG y) I) : ↥(block G z hG I) :=
  let h := existsUnique_adj_in_block_of_follows_inBlock G z hG hM hI y hy
  ⟨h.choose, h.choose_spec.1.1⟩

private theorem adj_matchedIn {I : Finset (Fin 7)} (hM : FollowsFanPairsInBlock G z hG I)
    (hI : I.card = 2) (y : Outer G z)
    (hy : Disjoint (labelGroups G z hG y) I) :
    G.Adj y.val (matchedIn G z hG hM hI y hy).val.val :=
  (existsUnique_adj_in_block_of_follows_inBlock G z hG hM hI y hy).choose_spec.1.2

private theorem eq_matchedIn_of_adj {I : Finset (Fin 7)} (hM : FollowsFanPairsInBlock G z hG I)
    (hI : I.card = 2) (y : Outer G z)
    (hy : Disjoint (labelGroups G z hG y) I) (x : ↥(block G z hG I))
    (hAdj : G.Adj y.val x.val.val) : x = matchedIn G z hG hM hI y hy :=
  Subtype.ext ((existsUnique_adj_in_block_of_follows_inBlock G z hG hM hI y hy).choose_spec.2
    x.val ⟨x.property, hAdj⟩)

/-- The adjacency bijection between two disjoint intact blocks. -/
def blockMatchingOfFollowsInBlock {I J : Finset (Fin 7)}
    (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J)
    (hMI : FollowsFanPairsInBlock G z hG I) (hMJ : FollowsFanPairsInBlock G z hG J) :
    ↥(block G z hG I) ≃ ↥(block G z hG J) := by
  have hIJ (x : ↥(block G z hG I)) : Disjoint (labelGroups G z hG x.val) J := by
    rw [(mem_block G z hG I _).mp x.property]
    exact hd
  have hJI (x : ↥(block G z hG J)) : Disjoint (labelGroups G z hG x.val) I := by
    rw [(mem_block G z hG J _).mp x.property]
    exact hd.symm
  let f (x : ↥(block G z hG I)) := matchedIn G z hG hMJ hJ x.val (hIJ x)
  let g (x : ↥(block G z hG J)) := matchedIn G z hG hMI hI x.val (hJI x)
  have hf (x : ↥(block G z hG I)) : G.Adj x.val.val (f x).val.val :=
    adj_matchedIn G z hG hMJ hJ x.val (hIJ x)
  have hg (x : ↥(block G z hG J)) : G.Adj x.val.val (g x).val.val :=
    adj_matchedIn G z hG hMI hI x.val (hJI x)
  exact ⟨f, g,
    fun x => (eq_matchedIn_of_adj G z hG hMI hI (f x).val (hJI _) x (hf x).symm).symm,
    fun x => (eq_matchedIn_of_adj G z hG hMJ hJ (g x).val (hIJ _) x (hg x).symm).symm⟩

theorem blockMatchingOfFollowsInBlock_eq_iff_adj {I J : Finset (Fin 7)}
    (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J)
    (hMI : FollowsFanPairsInBlock G z hG I) (hMJ : FollowsFanPairsInBlock G z hG J)
    (x : ↥(block G z hG I)) (y : ↥(block G z hG J)) :
    blockMatchingOfFollowsInBlock G z hG hI hJ hd hMI hMJ x = y ↔ G.Adj x.val.val y.val.val := by
  have hIJ : Disjoint (labelGroups G z hG x.val) J := by
    rw [(mem_block G z hG I _).mp x.property]
    exact hd
  change matchedIn G z hG hMJ hJ x.val hIJ = y ↔ _
  constructor
  · intro he
    rw [← he]
    exact adj_matchedIn G z hG hMJ hJ x.val hIJ
  · intro ha
    exact (eq_matchedIn_of_adj G z hG hMJ hJ x.val hIJ y ha).symm

/-- The adjacency bijection from one square to a disjoint square. -/
def blockMatching (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J) :
    ↥(block G z hG I) ≃ ↥(block G z hG J) :=
  blockMatchingOfFollowsInBlock G z hG hI hJ hd (hM.inBlock G z hG I) (hM.inBlock G z hG J)

theorem blockMatching_adj (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J)
    (x : ↥(block G z hG I)) :
    G.Adj x.val.val (blockMatching G z hG hM hI hJ hd x).val.val :=
  (blockMatchingOfFollowsInBlock_eq_iff_adj G z hG hI hJ hd
    (hM.inBlock G z hG I) (hM.inBlock G z hG J) x _).mp rfl

theorem blockMatching_eq_iff_adj (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J)
    (x : ↥(block G z hG I)) (y : ↥(block G z hG J)) :
    blockMatching G z hG hM hI hJ hd x = y ↔ G.Adj x.val.val y.val.val :=
  blockMatchingOfFollowsInBlock_eq_iff_adj G z hG hI hJ hd
    (hM.inBlock G z hG I) (hM.inBlock G z hG J) x y

/-- The residual neighbours select exactly one vertex on each available group pair. -/
def residualGroupEquiv (hM : FollowsFanPairs G z hG) (x : Outer G z) :
    ↥(residualExterior G z x) ≃ ↥(disjointGroupPairs (labelGroups G z hG x)) := by
  let A := ↥(residualExterior G z x)
  let B := ↥(disjointGroupPairs (labelGroups G z hG x))
  let f (y : A) : B := ⟨labelGroups G z hG y.val, (mem_disjointGroupPairs _ _).mpr
    ⟨card_labelGroups G z hG y.val, (residual_groups_disjoint G z hG hM y.property).symm⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v he
    let I := labelGroups G z hG u.val
    have hV : labelGroups G z hG v.val = I := (congrArg (fun p : B => p.val) he).symm
    obtain ⟨w, _, hUnique⟩ := existsUnique_adj_in_block G z hG hM
      (card_labelGroups G z hG u.val) x (residual_groups_disjoint G z hG hM u.property)
    apply Subtype.ext
    exact (hUnique u.val ⟨(mem_block G z hG I u.val).mpr rfl,
      adj_of_mem_residualExterior G z u.property⟩).trans
      (hUnique v.val ⟨(mem_block G z hG I v.val).mpr hV,
        adj_of_mem_residualExterior G z v.property⟩).symm
  · intro I
    obtain ⟨hCard, hDis⟩ := (mem_disjointGroupPairs _ _).mp I.property
    obtain ⟨y, hy, _⟩ := existsUnique_adj_in_block G z hG hM hCard x hDis.symm
    have hGroup := (mem_block G z hG I.val y).mp hy.1
    have hyRes : y ∈ residualExterior G z x := residualExterior_of_adj_disjoint G z hG hy.2
      (by simpa only [hGroup] using hDis.symm)
    exact ⟨⟨y, hyRes⟩, Subtype.ext hGroup⟩

/-- Triangles at an exterior vertex pair its ten residual neighbours along
disjoint labels in the Kneser graph on the five available fan groups. -/
theorem residual_petersen_pairing (hM : FollowsFanPairs G z hG) (x : Outer G z) :
    let e := residualGroupEquiv G z hG hM x
    ∃ p : FloodAsymmetryPairings.Pairing ↥(disjointGroupPairs (labelGroups G z hG x)),
      (∀ I, Disjoint I.val (p.partner I).val) ∧
      ∀ I J, G.Adj (e.symm I).val.val (e.symm J).val.val ↔ p.partner I = J := by
  let A := ↥(residualExterior G z x)
  let B := ↥(disjointGroupPairs (labelGroups G z hG x))
  let e := residualGroupEquiv G z hG hM x
  have hRead (y : A) : (e y).val = labelGroups G z hG y.val := rfl
  have hMate (y : A) : ∃! w : A, G.Adj y.val.val w.val.val := by
    obtain ⟨v, hv, hUnique⟩ := residualNeighbors_matching G hG
      ((mem_residualExterior G z x y.val).mp y.property)
    obtain ⟨hxv, hzv, _⟩ := (mem_residualNeighbors G).mp hv.1
    have hOut := (mem_exterior G).mp x.property
    let w : Outer G z := ⟨v, (mem_exterior G).mpr ⟨fun he => hOut.2 (he ▸ hxv.symm), hzv⟩⟩
    refine ⟨⟨w, (mem_residualExterior G z x w).mpr hv.1⟩, hv.2, fun t ht => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hUnique t.val.val ⟨(mem_residualExterior G z x t.val).mp t.property, ht⟩
  let p (y : A) : A := (hMate y).choose
  have hAdj (y : A) : G.Adj y.val.val (p y).val.val := (hMate y).choose_spec.1
  have hUnique (y w : A) (h : G.Adj y.val.val w.val.val) : w = p y :=
    (hMate y).choose_spec.2 w h
  have hInv (y : A) : p (p y) = y := (hUnique (p y) y (hAdj y).symm).symm
  have hNe (y : A) : p y ≠ y := fun he =>
    (hAdj y).ne (congrArg (fun w : A => w.val.val) he).symm
  let q (I : B) : B := e (p (e.symm I))
  have hInvQ : Function.Involutive q := by
    intro I
    simp only [q, Equiv.symm_apply_apply, hInv, Equiv.apply_symm_apply]
  have hNeQ (I : B) : q I ≠ I := fun he =>
    hNe (e.symm I) (e.injective (he.trans (e.apply_symm_apply I).symm))
  refine ⟨⟨q, hInvQ, hNeQ⟩, ?_, ?_⟩
  · intro I
    let y := e.symm I
    have hDiff : labelGroups G z hG y.val ≠ labelGroups G z hG (p y).val := fun he =>
      hNe y (e.injective (Subtype.ext (by simpa only [hRead] using he.symm)))
    have hDis := (adj_eq_or_disjoint_groups G z hG hM (hAdj y)).resolve_left hDiff
    have hI : labelGroups G z hG y.val = I.val := by
      have he := congrArg (fun J : B => J.val) (e.apply_symm_apply I)
      simpa only [hRead] using he
    rw [hI] at hDis
    exact hDis
  · intro I J
    change G.Adj (e.symm I).val.val (e.symm J).val.val ↔ q I = J
    constructor
    · intro h
      exact (congrArg e (hUnique (e.symm I) (e.symm J) h).symm).trans (e.apply_symm_apply J)
    · intro h
      have he : p (e.symm I) = e.symm J := e.injective (h.trans (e.apply_symm_apply J).symm)
      rw [← he]
      exact hAdj (e.symm I)

private theorem card_pairs_containing_group {I : Finset (Fin 7)} (hI : I.card = 2)
    {g : Fin 7} (hg : g ∉ I) :
    ((disjointGroupPairs I).filter (fun J => g ∈ J)).card = 4 := by
  have hIn : g ∈ (univ : Finset (Fin 7)) \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩
  have h := Finset.card_filter_powersetCard_subset ({g} : Finset (Fin 7))
    ((univ : Finset (Fin 7)) \ I) 2 (Finset.singleton_subset_iff.mpr hIn) (by simp)
  simpa only [disjointGroupPairs, Finset.singleton_subset_iff, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin, hI, Finset.card_singleton,
    show ((7 : ℕ) - 2 - 1).choose (2 - 1) = 4 by decide] using h

/-- Exactly two labels are paired with each other outside the star of an available group. -/
theorem card_pairing_avoiding_group {I : Finset (Fin 7)} (hI : I.card = 2) {g : Fin 7}
    (hg : g ∉ I) (p : FloodAsymmetryPairings.Pairing ↥(disjointGroupPairs I))
    (hDis : ∀ J, Disjoint J.val (p.partner J).val) :
    ((univ : Finset ↥(disjointGroupPairs I)).filter
      (fun J => g ∉ J.val ∧ g ∉ (p.partner J).val)).card = 2 := by
  let B := ↥(disjointGroupPairs I)
  let S := (univ : Finset B).filter (fun J => g ∈ J.val)
  let e : B ↪ Finset (Fin 7) := ⟨Subtype.val, Subtype.val_injective⟩
  have hImage : S.map e = (disjointGroupPairs I).filter (fun J => g ∈ J) := by
    ext J
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩
    · intro h
      obtain ⟨hJ, hgJ⟩ := Finset.mem_filter.mp h
      exact Finset.mem_map.mpr ⟨⟨J, hJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgJ⟩, rfl⟩
  have hS : S.card = 4 := by
    rw [← Finset.card_map e, hImage, card_pairs_containing_group hI hg]
  have hMate : (S.image p.partner).card = 4 := by
    rw [Finset.card_image_of_injective _ p.involutive.injective, hS]
  have hDisjoint : Disjoint S (S.image p.partner) := by
    apply Finset.disjoint_left.mpr
    intro J hJ hOther
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hOther
    exact Finset.disjoint_left.mp (hDis K) ((Finset.mem_filter.mp hK).2) ((Finset.mem_filter.mp hJ).2)
  have hMemMate (J : B) : J ∈ S.image p.partner ↔ g ∈ (p.partner J).val := by
    constructor
    · intro h
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      simpa only [p.involutive K] using (Finset.mem_filter.mp hK).2
    · intro h
      exact Finset.mem_image.mpr
        ⟨p.partner J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, p.involutive J⟩
  have hRest : ((univ : Finset B).filter (fun J => g ∉ J.val ∧ g ∉ (p.partner J).val)) =
      univ \ (S ∪ S.image p.partner) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, hMemMate, not_or, S]
  have hB : Fintype.card B = 10 := by
    norm_num [B, card_disjointGroupPairs, hI, Nat.choose_two_right]
  change ((univ : Finset B).filter _).card = 2
  rw [hRest, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hDisjoint, Finset.card_univ, hB, hS, hMate]

/-- Residual neighbours participating in a triangle whose labels avoid g. -/
def triangleNeighboursAvoiding (x : Outer G z) (g : Fin 7) : Finset (Outer G z) := by
  classical
  exact (residualExterior G z x).filter (fun y => g ∉ labelGroups G z hG y ∧
    ∃ w ∈ residualExterior G z x, G.Adj y.val w.val ∧ g ∉ labelGroups G z hG w)

theorem mem_triangleNeighboursAvoiding (x y : Outer G z) (g : Fin 7) :
    y ∈ triangleNeighboursAvoiding G z hG x g ↔
      y ∈ residualExterior G z x ∧ g ∉ labelGroups G z hG y ∧
        ∃ w ∈ residualExterior G z x, G.Adj y.val w.val ∧ g ∉ labelGroups G z hG w := by
  classical
  rw [triangleNeighboursAvoiding, Finset.mem_filter]

/-- There are exactly two residual neighbours on triangles avoiding an available fan group. -/
theorem card_triangleNeighboursAvoiding (hM : FollowsFanPairs G z hG)
    (x : Outer G z) {g : Fin 7} (hg : g ∉ labelGroups G z hG x) :
    (triangleNeighboursAvoiding G z hG x g).card = 2 := by
  classical
  let B := ↥(disjointGroupPairs (labelGroups G z hG x))
  let e := residualGroupEquiv G z hG hM x
  obtain ⟨p, hp, hAdj⟩ := residual_petersen_pairing G z hG hM x
  change ∀ I J : B, G.Adj (e.symm I).val.val (e.symm J).val.val ↔ p.partner I = J at hAdj
  let choices := (univ : Finset B).filter (fun J => g ∉ J.val ∧ g ∉ (p.partner J).val)
  let f (J : B) : Outer G z := (e.symm J).val
  have hGroup (J : B) : labelGroups G z hG (f J) = J.val :=
    congrArg (fun s : B => s.val) (e.apply_symm_apply J)
  have hInj : Function.Injective f := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hImage : choices.image f = triangleNeighboursAvoiding G z hG x g := by
    ext y
    constructor
    · intro hy
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hFirst, hSecond⟩ := (Finset.mem_filter.mp hJ).2
      refine (mem_triangleNeighboursAvoiding G z hG x (f J) g).mpr
        ⟨(e.symm J).property, by rwa [hGroup], f (p.partner J), (e.symm (p.partner J)).property,
          (hAdj J (p.partner J)).mpr rfl, by rwa [hGroup]⟩
    · intro hy
      obtain ⟨hyR, hyG, w, hwR, hyw, hwG⟩ := (mem_triangleNeighboursAvoiding G z hG x y g).mp hy
      let u : ↥(residualExterior G z x) := ⟨y, hyR⟩
      let v : ↥(residualExterior G z x) := ⟨w, hwR⟩
      have he : p.partner (e u) = e v := (hAdj (e u) (e v)).mp
        (by simpa only [Equiv.symm_apply_apply] using hyw)
      have hJ : e u ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyG, he.symm ▸ hwG⟩
      exact Finset.mem_image.mpr ⟨e u, hJ, congrArg (fun y : ↥(residualExterior G z x) => y.val)
        (e.symm_apply_apply u)⟩
  rw [← hImage, Finset.card_image_of_injective _ hInj]
  exact card_pairing_avoiding_group (card_labelGroups G z hG x) hg p hp

theorem mem_disjointExterior_singleton (g : Fin 7) (x : Outer G z) :
    x ∈ disjointExterior G z hG {g} ↔ g ∉ labelGroups G z hG x := by
  simp [disjointExterior, Finset.disjoint_singleton_right]

/-- Exterior triangles with pairwise disjoint group labels that avoid g. -/
def trianglesAvoiding (g : Fin 7) : Finset (Finset (Outer G z)) := by
  classical
  exact ((disjointExterior G z hG {g}).powersetCard 3).filter fun T =>
    (T : Set (Outer G z)).Pairwise fun x y =>
      G.Adj x.val y.val ∧ Disjoint (labelGroups G z hG x) (labelGroups G z hG y)

theorem mem_trianglesAvoiding (g : Fin 7) (T : Finset (Outer G z)) :
    T ∈ trianglesAvoiding G z hG g ↔ T ⊆ disjointExterior G z hG {g} ∧ T.card = 3 ∧
      (T : Set (Outer G z)).Pairwise (fun x y =>
        G.Adj x.val y.val ∧ Disjoint (labelGroups G z hG x) (labelGroups G z hG y)) := by
  classical
  simp [trianglesAvoiding, Finset.mem_powersetCard, and_assoc]

/-- A vertex outside the omitted group is in exactly one triangle avoiding that group. -/
theorem existsUnique_triangle_avoiding (hM : FollowsFanPairs G z hG) {g : Fin 7} (x : Outer G z)
    (hx : x ∈ disjointExterior G z hG {g}) :
    ∃! T : Finset (Outer G z), T ∈ trianglesAvoiding G z hG g ∧ x ∈ T := by
  classical
  let rel (u v : Outer G z) :=
    G.Adj u.val v.val ∧ Disjoint (labelGroups G z hG u) (labelGroups G z hG v)
  have hSymm {u v : Outer G z} (h : rel u v) : rel v u := ⟨h.1.symm, h.2.symm⟩
  let S := triangleNeighboursAvoiding G z hG x g
  have hCard : S.card = 2 := card_triangleNeighboursAvoiding G z hG hM x
    ((mem_disjointExterior_singleton G z hG g x).mp hx)
  obtain ⟨y, w, hne, hPair⟩ := Finset.card_eq_two.mp hCard
  have hY : y ∈ S := by simp [hPair]
  have hW : w ∈ S := by simp [hPair]
  have hYdata := (mem_triangleNeighboursAvoiding G z hG x y g).mp hY
  have hWdata := (mem_triangleNeighboursAvoiding G z hG x w g).mp hW
  have hAdjYW : G.Adj y.val w.val := by
    obtain ⟨v, hvR, hvAdj, hvG⟩ := hYdata.2.2
    have hvS : v ∈ S := (mem_triangleNeighboursAvoiding G z hG x v g).mpr
      ⟨hvR, hvG, y, hYdata.1, hvAdj.symm, hYdata.2.1⟩
    rw [hPair] at hvS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
    rcases hvS with rfl | rfl
    · exact (hvAdj.ne rfl).elim
    · exact hvAdj
  let e := residualGroupEquiv G z hG hM x
  let yR : ↥(residualExterior G z x) := ⟨y, hYdata.1⟩
  let wR : ↥(residualExterior G z x) := ⟨w, hWdata.1⟩
  have hDiff : labelGroups G z hG y ≠ labelGroups G z hG w := by
    intro he
    have he' : e yR = e wR := Subtype.ext he
    exact hne (congrArg (fun t : ↥(residualExterior G z x) => t.val) (e.injective he'))
  have hYW : rel y w := ⟨hAdjYW,
    (adj_eq_or_disjoint_groups G z hG hM hAdjYW).resolve_left hDiff⟩
  have hRel (u : Outer G z) (hu : u ∈ S) : rel x u := by
    have huR := ((mem_triangleNeighboursAvoiding G z hG x u g).mp hu).1
    exact ⟨adj_of_mem_residualExterior G z huR, residual_groups_disjoint G z hG hM huR⟩
  have hPairwise : (S : Set (Outer G z)).Pairwise rel := by
    rw [hPair, Finset.coe_insert, Finset.coe_singleton, Set.pairwise_pair]
    exact fun _ => ⟨hYW, hSymm hYW⟩
  have hNot : x ∉ S := fun h => (hRel x h).1.ne rfl
  have hTriangle : insert x S ∈ trianglesAvoiding G z hG g := by
    apply (mem_trianglesAvoiding G z hG g _).mpr
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.insert_subset_iff.mpr
      exact ⟨hx, fun u hu => (mem_disjointExterior_singleton G z hG g u).mpr
        ((mem_triangleNeighboursAvoiding G z hG x u g).mp hu).2.1⟩
    · rw [Finset.card_insert_of_notMem hNot, hCard]
    · rw [Finset.coe_insert]
      exact hPairwise.insert (fun u hu _ => ⟨hRel u hu, hSymm (hRel u hu)⟩)
  refine ⟨insert x S, ⟨hTriangle, Finset.mem_insert_self _ _⟩, ?_⟩
  intro T hT
  obtain ⟨hSub, hTCard, hTPair⟩ := (mem_trianglesAvoiding G z hG g T).mp hT.1
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    by_cases he : u = x
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have huErase : u ∈ T.erase x := Finset.mem_erase.mpr ⟨he, hu⟩
      have hOne : ((T.erase x).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem huErase, Finset.card_erase_of_mem hT.2, hTCard]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hOne]; decide)
      obtain ⟨hvu, hve⟩ := Finset.mem_erase.mp hv
      obtain ⟨hvx, hvT⟩ := Finset.mem_erase.mp hve
      have hXU := hTPair hT.2 hu (Ne.symm he)
      have hXV := hTPair hT.2 hvT (Ne.symm hvx)
      have hUV := hTPair hu hvT (Ne.symm hvu)
      apply Finset.mem_insert_of_mem
      apply (mem_triangleNeighboursAvoiding G z hG x u g).mpr
      exact ⟨residualExterior_of_adj_disjoint G z hG hXU.1 hXU.2,
        (mem_disjointExterior_singleton G z hG g u).mp (hSub hu), v,
        residualExterior_of_adj_disjoint G z hG hXV.1 hXV.2, hUV.1,
        (mem_disjointExterior_singleton G z hG g v).mp (hSub hvT)⟩
  · rw [((mem_trianglesAvoiding G z hG g _).mp hTriangle).2.1, hTCard]

/-- For each omitted group, twenty triangles partition the sixty
exterior vertices that avoid that group. -/
theorem trianglesAvoiding_partition (hM : FollowsFanPairs G z hG) (g : Fin 7) :
    (trianglesAvoiding G z hG g).card = 20 ∧
    (trianglesAvoiding G z hG g : Set (Finset (Outer G z))).PairwiseDisjoint id ∧
    (trianglesAvoiding G z hG g).biUnion id = disjointExterior G z hG {g} := by
  classical
  let T := trianglesAvoiding G z hG g
  have hCover : T.biUnion id = disjointExterior G z hG {g} := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨S, hS, hx⟩
      exact ((mem_trianglesAvoiding G z hG g S).mp hS).1 hx
    · intro hx
      obtain ⟨S, hS, _⟩ := existsUnique_triangle_avoiding G z hG hM x hx
      exact ⟨S, hS.1, hS.2⟩
  have hDis : (T : Set (Finset (Outer G z))).PairwiseDisjoint id := by
    intro S hS U hU hne
    apply Finset.disjoint_left.mpr
    intro x hxS hxU
    have hx := ((mem_trianglesAvoiding G z hG g S).mp hS).1 hxS
    obtain ⟨W, _, hUnique⟩ := existsUnique_triangle_avoiding G z hG hM x hx
    exact hne ((hUnique S ⟨hS, hxS⟩).trans (hUnique U ⟨hU, hxU⟩).symm)
  refine ⟨?_, hDis, hCover⟩
  have h := congrArg Finset.card hCover
  rw [Finset.card_biUnion hDis, card_disjointExterior_eq] at h
  have hSum : (∑ S ∈ T, (id S).card) = ∑ _ ∈ T, (3 : ℕ) :=
    Finset.sum_congr rfl (fun S hS => ((mem_trianglesAvoiding G z hG g S).mp hS).2.1)
  rw [hSum] at h
  norm_num [Nat.choose_two_right] at h
  change T.card = 20
  omega

end

end FloodAsymmetryFiberCover
end

section

/-!
# Opposition in the four-sheet exterior cover

The signs of opposite vertex pairs give three orthogonal rows over the
six blocks across a split of the fan groups into three and four. Each
split forces two opposition-changing matchings. Cancellation at individual
fan labels makes the number of such matchings at each square even.
Together these conditions give at least fourteen matchings in the cover.
-/

namespace FloodAsymmetryOpposition

open Finset
open scoped BigOperators

noncomputable section

private abbrev IsSign (a : ℤ) : Prop := a = 1 ∨ a = -1

private theorem sign_sq {a : ℤ} (h : IsSign a) : a * a = 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem sign_mul {a b : ℤ} (ha : IsSign a) (hb : IsSign b) : IsSign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [IsSign]

private theorem sign_bounds {a : ℤ} (h : IsSign a) : -1 ≤ a ∧ a ≤ 1 := by
  rcases h with rfl | rfl <;> norm_num

private theorem sum_card_filter_flip {X Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel p] :
    (∑ x ∈ s, (t.filter (p x)).card) =
      ∑ y ∈ t, (s.filter (fun x => p x y)).card := calc
  _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl (fun x _ => (Finset.sum_boole (R := ℕ) (p x) t).symm)
  _ = ∑ y ∈ t, ∑ x ∈ s, if p x y then (1 : ℕ) else 0 := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl (fun y _ => Finset.sum_boole (R := ℕ) (fun x => p x y) s)

section SignArrays

variable {K X : Type*}

private abbrev correlation (s : Finset X) (f g : X → ℤ) : ℤ :=
  ∑ x ∈ s, f x * g x

private abbrev BalancedSigns (s : Finset X) (f : X → ℤ) : Prop :=
  (∀ x ∈ s, IsSign (f x)) ∧ ∑ x ∈ s, f x = 0

private abbrev Aligned (s : Finset X) (f g : X → ℤ) : Prop :=
  ∃ a : ℤ, IsSign a ∧ ∀ x ∈ s, g x = a * f x

private theorem balancedSigns_of_equiv {Y : Type*} (s : Finset X) (t : Finset Y) (e : ↥t ≃ ↥s)
    (f : X → ℤ) (g : Y → ℤ) (hf : BalancedSigns s f)
    (hEq : ∀ y : ↥t, g y.val = f (e y).val) : BalancedSigns t g := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [show g y = f (e ⟨y, hy⟩).val from hEq ⟨y, hy⟩]
    exact hf.1 _ (e ⟨y, hy⟩).property
  calc
    _ = ∑ y : ↥t, g y.val := (Finset.sum_coe_sort t g).symm
    _ = ∑ y : ↥t, f (e y).val := Finset.sum_congr rfl (fun y _ => hEq y)
    _ = ∑ x : ↥s, f x.val := Equiv.sum_comp e (fun x : ↥s => f x.val)
    _ = ∑ x ∈ s, f x := Finset.sum_coe_sort s f
    _ = 0 := hf.2

private theorem card_even_of_sign_sum_zero (s : Finset X) (f : X → ℤ)
    (hf : BalancedSigns s f) : 2 ∣ s.card := by
  have hTerm (x : X) (hx : x ∈ s) :
      (2 : ℤ) * (if f x = 1 then 1 else 0) = 1 + f x := by
    rcases hf.1 x hx with he | he <;> norm_num [he]
  have he := Finset.sum_congr rfl hTerm
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one, hf.2, add_zero] at he
  exact ⟨(s.filter (fun x => f x = 1)).card, by exact_mod_cast he.symm⟩

private theorem correlation_of_alignment (s : Finset X) (f g : X → ℤ)
    (hf : ∀ x ∈ s, IsSign (f x)) (a : ℤ) (halign : ∀ x ∈ s, g x = a * f x) :
    correlation s f g = (s.card : ℤ) * a := by
  calc
    correlation s f g = ∑ x ∈ s, a := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [halign x hx]
      calc
        _ = a * (f x * f x) := by ring
        _ = a := by rw [sign_sq (hf x hx), mul_one]
    _ = _ := by simp

private theorem alignment_of_extreme_correlation (s : Finset X) (f g : X → ℤ)
    (hf : ∀ x ∈ s, IsSign (f x)) (hg : ∀ x ∈ s, IsSign (g x))
    (a : ℤ) (ha : IsSign a) (hd : correlation s f g = (s.card : ℤ) * a) :
    ∀ x ∈ s, g x = a * f x := by
  have hNonneg (x : X) (hx : x ∈ s) : 0 ≤ 1 - a * (f x * g x) :=
    sub_nonneg.mpr (sign_bounds (sign_mul ha (sign_mul (hf x hx) (hg x hx)))).2
  have hSum : ∑ x ∈ s, (1 - a * (f x * g x)) = 0 := by
    calc
      _ = (s.card : ℤ) - a * correlation s f g := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (s.card : ℤ) - (s.card : ℤ) * (a * a) := by rw [hd]; ring
      _ = _ := by rw [sign_sq ha, mul_one, sub_self]
  intro x hx
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum x hx
  have hOne : a * (f x * g x) = 1 := by omega
  calc
    g x = (a * a) * (f x * f x) * g x := by rw [sign_sq ha, sign_sq (hf x hx), one_mul, one_mul]
    _ = (a * (f x * g x)) * (a * f x) := by ring
    _ = _ := by rw [hOne, one_mul]

private theorem aligned_of_nonzero_correlation (s : Finset X) (hs : s.card = 4)
    (f g : X → ℤ) (hf : BalancedSigns s f) (hg : BalancedSigns s g)
    (hne : correlation s f g ≠ 0) : Aligned s f g := by
  classical
  have hIdentity : 4 * ((s.filter (fun x => f x = 1 ∧ g x = 1)).card : ℤ) =
      4 + correlation s f g := by
    simpa [hs, hf.2, hg.2, correlation] using
      FloodNewF1.sign_type_card_identity s f g hf.1 hg.1 1 1 (Or.inl rfl) (Or.inl rfl)
  have hLower : -4 ≤ correlation s f g := calc
    _ = ∑ _x ∈ s, (-1 : ℤ) := by simp [hs]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => (sign_bounds (sign_mul (hf.1 x hx) (hg.1 x hx))).1)
  have hUpper : correlation s f g ≤ 4 := calc
    _ ≤ ∑ _x ∈ s, (1 : ℤ) :=
      Finset.sum_le_sum (fun x hx => (sign_bounds (sign_mul (hf.1 x hx) (hg.1 x hx))).2)
    _ = _ := by simp [hs]
  have hCases : correlation s f g = -4 ∨ correlation s f g = 4 := by omega
  rcases hCases with h | h
  · exact ⟨-1, Or.inr rfl, alignment_of_extreme_correlation s f g hf.1 hg.1 (-1)
      (Or.inr rfl) (by norm_num [hs]; exact h)⟩
  · exact ⟨1, Or.inl rfl, alignment_of_extreme_correlation s f g hf.1 hg.1 1
      (Or.inl rfl) (by norm_num [hs]; exact h)⟩

private theorem split_of_not_aligned (s : Finset X) (hs : s.card = 4)
    (f g : X → ℤ) (hf : BalancedSigns s f) (hg : BalancedSigns s g)
    (h : ¬ Aligned s f g) :
    ∃ x ∈ s, ∃ y ∈ s, f x = f y ∧ g x ≠ g y := by
  classical
  have hz : correlation s f g = 0 :=
    not_ne_iff.mp (fun hn => h (aligned_of_nonzero_correlation s hs f g hf hg hn))
  have hCount (b : ℤ) (hb : IsSign b) :
      (s.filter (fun x => f x = 1 ∧ g x = b)).card = 1 := by
    have he := FloodNewF1.sign_type_card_identity s f g hf.1 hg.1 1 b (Or.inl rfl) hb
    have hProduct : (∑ x ∈ s, f x * g x) = 0 := hz
    simp only [hs, hf.2, hg.2, hProduct, mul_zero, add_zero] at he
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < _ from by rw [hCount 1 (Or.inl rfl)]; decide)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < _ from by rw [hCount (-1) (Or.inr rfl)]; decide)
  obtain ⟨hxs, hxf, hxg⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyf, hyg⟩ := Finset.mem_filter.mp hy
  exact ⟨x, hxs, y, hys, hxf.trans hyf.symm, by rw [hxg, hyg]; decide⟩

variable [DecidableEq K]

private theorem aligned_everywhere_of_one_exception
    (targets bad : Finset K) (hSize : targets.card = 6) (hBad : bad.card ≤ 1)
    (cells : K → Finset X) (hCell : ∀ k ∈ targets, (cells k).card = 4)
    (f g : K → X → ℤ)
    (hf : ∀ k ∈ targets, BalancedSigns (cells k) (f k))
    (hg : ∀ k ∈ targets, BalancedSigns (cells k) (g k))
    (hOrth : ∑ k ∈ targets, correlation (cells k) (f k) (g k) = 0)
    (hGood : ∀ k ∈ targets, k ∉ bad → Aligned (cells k) (f k) (g k)) :
    ∀ k ∈ targets, Aligned (cells k) (f k) (g k) := by
  classical
  intro k hk
  apply aligned_of_nonzero_correlation (cells k) (hCell k hk) (f k) (g k) (hf k hk) (hg k hk)
  intro hz
  have hkBad : k ∈ bad := by
    by_contra hn
    obtain ⟨a, ha, hRel⟩ := hGood k hk hn
    have he := correlation_of_alignment (cells k) (f k) (g k) (hf k hk).1 a hRel
    rw [hz, hCell k hk] at he
    rcases ha with rfl | rfl <;> norm_num at he
  let five := targets.erase k
  have hFive : five.card = 5 := by rw [Finset.card_erase_of_mem hk, hSize]
  have hRest (j : K) (hj : j ∈ five) : Aligned (cells j) (f j) (g j) := by
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    exact hGood j hj' (fun hjBad => hne (Finset.card_le_one.mp hBad j hjBad k hkBad))
  let a (j : K) : ℤ := if hj : j ∈ five then (hRest j hj).choose else 1
  have ha (j : K) (hj : j ∈ five) : IsSign (a j) := by
    simp only [a, dif_pos hj]
    exact (hRest j hj).choose_spec.1
  have hTerm (j : K) (hj : j ∈ five) : correlation (cells j) (f j) (g j) = 4 * a j := by
    have hj' := (Finset.mem_erase.mp hj).2
    have hRel : ∀ x ∈ cells j, g j x = a j * f j x := by
      simpa only [a, dif_pos hj] using (hRest j hj).choose_spec.2
    have he := correlation_of_alignment (cells j) (f j) (g j) (hf j hj').1 (a j) hRel
    norm_num [hCell j hj'] at he
    exact he
  have hSum : ∑ j ∈ five, correlation (cells j) (f j) (g j) = 0 := by
    rw [← hOrth]
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hn
    have he : j = k := by
      by_contra hne
      exact hn (Finset.mem_erase.mpr ⟨hne, hj⟩)
    simpa only [he] using hz
  have h := Finset.sum_congr rfl hTerm
  rw [hSum, ← Finset.mul_sum] at h
  have haSum : ∑ j ∈ five, a j = 0 := by omega
  have he := card_even_of_sign_sum_zero five a ⟨ha, haSum⟩
  rw [hFive] at he
  exact (by decide : ¬ 2 ∣ (5 : ℕ)) he

private theorem two_exceptions_in_orthogonal_rows
    (targets bad : Finset K) (hSize : targets.card = 6)
    (cells : K → Finset X) (hCell : ∀ k ∈ targets, (cells k).card = 4)
    (f g h : K → X → ℤ)
    (hf : ∀ k ∈ targets, BalancedSigns (cells k) (f k))
    (hg : ∀ k ∈ targets, BalancedSigns (cells k) (g k))
    (hh : ∀ k ∈ targets, BalancedSigns (cells k) (h k))
    (hFG : ∑ k ∈ targets, correlation (cells k) (f k) (g k) = 0)
    (hFH : ∑ k ∈ targets, correlation (cells k) (f k) (h k) = 0)
    (hGH : ∑ k ∈ targets, correlation (cells k) (g k) (h k) = 0)
    (hGood : ∀ k ∈ targets, k ∉ bad → Aligned (cells k) (f k) (g k) ∧ Aligned (cells k) (f k) (h k)) :
    2 ≤ bad.card := by
  classical
  by_contra hFew
  have hBad : bad.card ≤ 1 := by omega
  have ha := aligned_everywhere_of_one_exception targets bad hSize hBad
    cells hCell f g hf hg hFG (fun k hk hne => (hGood k hk hne).1)
  have hb := aligned_everywhere_of_one_exception targets bad hSize hBad
    cells hCell f h hf hh hFH (fun k hk hne => (hGood k hk hne).2)
  let a (k : K) := if hk : k ∈ targets then (ha k hk).choose else (1 : ℤ)
  let b (k : K) := if hk : k ∈ targets then (hb k hk).choose else (1 : ℤ)
  have haSign (k : K) (hk : k ∈ targets) : IsSign (a k) := by
    simpa only [a, dif_pos hk] using (ha k hk).choose_spec.1
  have hbSign (k : K) (hk : k ∈ targets) : IsSign (b k) := by
    simpa only [b, dif_pos hk] using (hb k hk).choose_spec.1
  have hGa (k : K) (hk : k ∈ targets) (x : X) (hx : x ∈ cells k) : g k x = a k * f k x := by
    simpa only [a, dif_pos hk] using (ha k hk).choose_spec.2 x hx
  have hHb (k : K) (hk : k ∈ targets) (x : X) (hx : x ∈ cells k) : h k x = b k * f k x := by
    simpa only [b, dif_pos hk] using (hb k hk).choose_spec.2 x hx
  have hScalarSum (p q : K → X → ℤ) (c : K → ℤ)
      (hp : ∀ k ∈ targets, BalancedSigns (cells k) (p k))
      (hRel : ∀ k ∈ targets, ∀ x ∈ cells k, q k x = c k * p k x)
      (hOrth : ∑ k ∈ targets, correlation (cells k) (p k) (q k) = 0) :
      ∑ k ∈ targets, c k = 0 := by
    have he := Finset.sum_congr rfl (fun k hk => by
      have hTerm := correlation_of_alignment (cells k) (p k) (q k) (hp k hk).1 (c k) (hRel k hk)
      norm_num [hCell k hk] at hTerm
      exact hTerm)
    rw [hOrth, ← Finset.mul_sum] at he
    omega
  have ha0 := hScalarSum f g a hf hGa hFG
  have hb0 := hScalarSum f h b hf hHb hFH
  have hab0 := hScalarSum g h (fun k => a k * b k) hg (fun k hk x hx => by
    rw [hGa k hk x hx, hHb k hk x hx]
    calc
      _ = (a k * a k) * (b k * f k x) := by rw [sign_sq (haSign k hk), one_mul]
      _ = _ := by ring) hGH
  have he := FloodNewF1.sign_type_card_identity targets a b haSign hbSign 1 1 (Or.inl rfl) (Or.inl rfl)
  norm_num [hSize, ha0, hb0, hab0] at he
  omega

end SignArrays

section Graph

open FloodGraphFoundation FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private def bitSign (b : Bool) : ℤ := if b then -1 else 1

private theorem bitSign_isSign (b : Bool) : IsSign (bitSign b) := by
  cases b <;> norm_num [bitSign, IsSign]

private theorem sum_bitSign : (∑ b : Bool, bitSign b) = 0 := by
  simp [bitSign]

private theorem adj_fan_coord_blockCoords (i j : Fin 7) (hij : i ≠ j)
    (k : Fin 7) (b : Bool) (p : Bool × Bool) :
    G.Adj (fanCoords G hG z (k, b)).val (blockCoords G z hG i j hij p).val.val ↔
      (k = i ∧ b = p.1) ∨ (k = j ∧ b = p.2) := by
  rw [G.adj_comm, ← mem_labelsAt, labelsAt_blockCoords]
  simp only [Finset.mem_insert, Finset.mem_singleton, (fanCoords G hG z).injective.eq_iff, Prod.mk.injEq]

/-- The two parity classes of a square, from the bits of its fan labels. -/
def paritySign (x : Outer G z) : ℤ :=
  ∏ a ∈ labelsAt G z x.val, bitSign ((fanCoords G hG z).symm a).2

private theorem paritySign_blockCoords (i j : Fin 7) (hij : i ≠ j) (p : Bool × Bool) :
    paritySign G z hG (blockCoords G z hG i j hij p).val = bitSign p.1 * bitSign p.2 := by
  have hne : fanCoords G hG z (i, p.1) ≠ fanCoords G hG z (j, p.2) :=
    fun h => hij (congrArg Prod.fst ((fanCoords G hG z).injective h))
  rw [paritySign, labelsAt_blockCoords, Finset.prod_pair hne]
  simp only [Equiv.symm_apply_apply]

private theorem paritySign_isSign (x : Outer G z) : IsSign (paritySign G z hG x) := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp (card_labelsAt G z hG x)
  rw [paritySign, he, Finset.prod_pair hab]
  exact sign_mul (bitSign_isSign _) (bitSign_isSign _)

private theorem sum_paritySign_block {I : Finset (Fin 7)} (hI : I.card = 2) :
    (∑ x ∈ block G z hG I, paritySign G z hG x) = 0 := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  rw [← Finset.sum_coe_sort (block G z hG {i, j}),
    ← Equiv.sum_comp (blockCoords G z hG i j hij) (fun x => paritySign G z hG x.val)]
  simp_rw [paritySign_blockCoords]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_bitSign, mul_zero, Finset.sum_const_zero]

private theorem bitSign_mul_bitSign (b c : Bool) :
    bitSign b * bitSign c = if b = c then 1 else -1 := by
  cases b <;> cases c <;> norm_num [bitSign]

/-- Inside a square, adjacency is exactly inequality of parity. -/
theorem adj_iff_paritySign_ne (hM : FollowsFanPairs G z hG) {I : Finset (Fin 7)}
    (hI : I.card = 2) {x y : Outer G z} (hx : x ∈ block G z hG I) (hy : y ∈ block G z hG I) :
    G.Adj x.val y.val ↔ paritySign G z hG x ≠ paritySign G z hG y := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  obtain ⟨p, hp⟩ := (blockCoords G z hG i j hij).surjective ⟨x, hx⟩
  obtain ⟨q, hq⟩ := (blockCoords G z hG i j hij).surjective ⟨y, hy⟩
  have hNeIff (a b : ℤ) (ha : IsSign a) (hb : IsSign b) : a ≠ b ↔ a * b = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hp' : (blockCoords G z hG i j hij p).val = x := congrArg Subtype.val hp
  have hq' : (blockCoords G z hG i j hij q).val = y := congrArg Subtype.val hq
  rw [← hp', ← hq', adj_blockCoords_iff G z hG hM,
    paritySign_blockCoords, paritySign_blockCoords,
    hNeIff _ _ (sign_mul (bitSign_isSign _) (bitSign_isSign _))
      (sign_mul (bitSign_isSign _) (bitSign_isSign _))]
  have hProduct : (bitSign p.1 * bitSign p.2) * (bitSign q.1 * bitSign q.2) =
      (bitSign p.1 * bitSign q.1) * (bitSign p.2 * bitSign q.2) := by ring
  rw [hProduct, bitSign_mul_bitSign, bitSign_mul_bitSign]
  by_cases hpq₁ : p.1 = q.1 <;> by_cases hpq₂ : p.2 = q.2 <;> norm_num [hpq₁, hpq₂]

/-- Transfer the parity signs of one block by adjacency. -/
def propagatedSign (I : Finset (Fin 7)) (v : V) : ℤ :=
  ∑ x ∈ block G z hG I, if G.Adj v x.val then paritySign G z hG x else 0

private theorem propagatedSign_eq_of_adj (hM : FollowsFanPairs G z hG)
    {I : Finset (Fin 7)} (hI : I.card = 2) {x y : Outer G z}
    (hx : x ∈ block G z hG I) (hy : Disjoint (labelGroups G z hG y) I) (hAdj : G.Adj y.val x.val) :
    propagatedSign G z hG I y.val = paritySign G z hG x := by
  obtain ⟨w, _, hUnique⟩ := existsUnique_adj_in_block G z hG hM hI y hy
  rw [propagatedSign, Finset.sum_eq_single_of_mem x hx, if_pos hAdj]
  intro u hu hne
  apply if_neg
  intro he
  exact hne ((hUnique u ⟨hu, he⟩).trans (hUnique x ⟨hx, hAdj⟩).symm)


private theorem propagatedSign_balanced (hM : FollowsFanPairs G z hG) {I J : Finset (Fin 7)}
    (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J) :
    BalancedSigns (block G z hG J) (fun y => propagatedSign G z hG I y.val) := by
  let e := blockMatching G z hG hM hJ hI hd.symm
  have he := blockMatching_adj G z hG hM hJ hI hd.symm
  apply balancedSigns_of_equiv (block G z hG I) (block G z hG J) e (paritySign G z hG)
  · exact ⟨fun x _ => paritySign_isSign G z hG x, sum_paritySign_block G z hG hI⟩
  · intro y
    have hy : Disjoint (labelGroups G z hG y.val) I := by
      rw [(mem_block G z hG J y.val).mp y.property]
      exact hd.symm
    exact propagatedSign_eq_of_adj G z hG hM hI (e y).property hy (he y)

/-- Over one matching, the two opposite pairs are transferred with a fixed sign. -/
def PreservesOpposition (I J : Finset (Fin 7)) : Prop :=
  ∃ a : ℤ, IsSign a ∧ ∀ x ∈ block G z hG I, ∀ y ∈ block G z hG J, G.Adj x.val y.val →
    paritySign G z hG x = a * paritySign G z hG y

theorem preservesOpposition_symm {I J : Finset (Fin 7)} (h : PreservesOpposition G z hG I J) :
    PreservesOpposition G z hG J I := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, ha, fun y hy x hx hAdj => ?_⟩
  rw [he x hx y hy hAdj.symm, ← mul_assoc, sign_sq ha, one_mul]

private theorem propagation_alignment (hM : FollowsFanPairs G z hG) {I J : Finset (Fin 7)}
    (hI : I.card = 2) (hd : Disjoint I J) (h : PreservesOpposition G z hG I J) :
    Aligned (block G z hG J) (paritySign G z hG) (fun y => propagatedSign G z hG I y.val) := by
  obtain ⟨a, ha, hAlign⟩ := h
  refine ⟨a, ha, fun y hy => ?_⟩
  have hDis : Disjoint (labelGroups G z hG y) I := by
    rw [(mem_block G z hG J y).mp hy]
    exact hd.symm
  obtain ⟨x, hx, _⟩ := existsUnique_adj_in_block G z hG hM hI y hDis
  exact (propagatedSign_eq_of_adj G z hG hM hI hx.1 hDis hx.2).trans (hAlign x hx.1 y hy hx.2.symm)

private theorem propagation_alignment_iff (hM : FollowsFanPairs G z hG) {I J : Finset (Fin 7)}
    (hI : I.card = 2) (hd : Disjoint I J) :
    PreservesOpposition G z hG I J ↔
      Aligned (block G z hG J) (paritySign G z hG) (fun y => propagatedSign G z hG I y.val) := by
  refine ⟨propagation_alignment G z hG hM hI hd, ?_⟩
  rintro ⟨a, ha, hAlign⟩
  refine ⟨a, ha, fun x hx y hy hAdj => ?_⟩
  have hDis : Disjoint (labelGroups G z hG y) I := by
    rw [(mem_block G z hG J y).mp hy]
    exact hd.symm
  exact (propagatedSign_eq_of_adj G z hG hM hI hx hDis hAdj.symm).symm.trans (hAlign y hy)

/-- A matching that changes opposition takes some opposite pair to an edge. -/
theorem exists_opposite_pair_sent_to_adjacent (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hI : I.card = 2) (hJ : J.card = 2) (hd : Disjoint I J)
    (hFail : ¬ PreservesOpposition G z hG I J) :
    ∃ x ∈ block G z hG I, ∃ x' ∈ block G z hG I,
      ∃ y ∈ block G z hG J, ∃ y' ∈ block G z hG J,
        x ≠ x' ∧ ¬ G.Adj x.val x'.val ∧ G.Adj x.val y.val ∧ G.Adj x'.val y'.val ∧
          G.Adj y.val y'.val := by
  let p := paritySign G z hG
  let q (x : Outer G z) := propagatedSign G z hG J x.val
  have hDis (x : Outer G z) (hx : x ∈ block G z hG I) :
      Disjoint (labelGroups G z hG x) J := by
    rw [(mem_block G z hG I x).mp hx]
    exact hd
  have hTransfer {x y : Outer G z} (hx : x ∈ block G z hG I) (hy : y ∈ block G z hG J)
      (hAdj : G.Adj x.val y.val) : q x = p y :=
    propagatedSign_eq_of_adj G z hG hM hJ hy (hDis x hx) hAdj
  have hNotAligned : ¬ Aligned (block G z hG I) p q := by
    rintro ⟨a, ha, hRel⟩
    apply hFail
    refine ⟨a, ha, fun x hx y hy hAdj => ?_⟩
    change p x = a * p y
    rw [← hTransfer hx hy hAdj, hRel x hx, ← mul_assoc, sign_sq ha, one_mul]
  obtain ⟨x, hx, x', hx', hp, hq⟩ := split_of_not_aligned _ (card_block G z hG hI) p q
    ⟨fun v _ => paritySign_isSign G z hG v, sum_paritySign_block G z hG hI⟩
    (propagatedSign_balanced G z hG hM hJ hI hd.symm) hNotAligned
  obtain ⟨y, ⟨hy, hxy⟩, _⟩ := existsUnique_adj_in_block G z hG hM hJ x (hDis x hx)
  obtain ⟨y', ⟨hy', hxy'⟩, _⟩ := existsUnique_adj_in_block G z hG hM hJ x' (hDis x' hx')
  refine ⟨x, hx, x', hx', y, hy, y', hy', fun h => hq (congrArg q h),
    fun h => (adj_iff_paritySign_ne G z hG hM hI hx hx').mp h hp, hxy, hxy', ?_⟩
  apply (adj_iff_paritySign_ne G z hG hM hJ hy hy').mpr
  rwa [hTransfer hx hy hxy, hTransfer hx' hy' hxy'] at hq

private theorem propagatedSign_zero_of_no_neighbors (I : Finset (Fin 7)) (v : V)
    (h : ∀ x ∈ block G z hG I, ¬ G.Adj v x.val) : propagatedSign G z hG I v = 0 :=
  Finset.sum_eq_zero (fun x hx => if_neg (h x hx))

private theorem propagatedSign_zero_on_fan {I : Finset (Fin 7)} (hI : I.card = 2) (a : Fan G z) :
    propagatedSign G z hG I a.val = 0 := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  rw [propagatedSign, ← Finset.sum_coe_sort (block G z hG {i, j}),
    ← Equiv.sum_comp (blockCoords G z hG i j hij) (fun x =>
      if G.Adj a.val x.val.val then paritySign G z hG x.val else 0)]
  obtain ⟨⟨k, b⟩, rfl⟩ := (fanCoords G hG z).surjective a
  simp_rw [adj_fan_coord_blockCoords G z hG i j hij k b, paritySign_blockCoords]
  by_cases hi : k = i
  · simp only [hi, hij, true_and, false_and, or_false]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    by_cases hb : b = u
    · simp only [if_pos hb, ← Finset.mul_sum, sum_bitSign, mul_zero]
    · simp only [if_neg hb, Finset.sum_const_zero]
  · by_cases hj : k = j
    · simp only [hj, Ne.symm hij, false_and, true_and, false_or]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      by_cases hb : b = v
      · simp only [if_pos hb, ← Finset.sum_mul, sum_bitSign, zero_mul]
      · simp only [if_neg hb, Finset.sum_const_zero]
    · simp [hi, hj]

private theorem propagatedSign_zero_off_exterior {I : Finset (Fin 7)} (hI : I.card = 2)
    {v : V} (hv : v ∉ exterior G z) : propagatedSign G z hG I v = 0 := by
  by_cases hRoot : z = v
  · subst v
    exact propagatedSign_zero_of_no_neighbors G z hG I z (fun x _ => ((mem_exterior G).mp x.property).2)
  · by_cases hFan : G.Adj z v
    · let a : Fan G z := ⟨v, (SimpleGraph.mem_neighborFinset G z v).mpr hFan⟩
      exact propagatedSign_zero_on_fan G z hG hI a
    · exact (hv ((mem_exterior G).mpr ⟨hRoot, hFan⟩)).elim

private theorem propagatedSign_zero_on_overlapping_block (hM : FollowsFanPairs G z hG)
    (I : Finset (Fin 7)) (y : Outer G z) (hNe : labelGroups G z hG y ≠ I)
    (hOverlap : ¬ Disjoint (labelGroups G z hG y) I) : propagatedSign G z hG I y.val = 0 := by
  refine propagatedSign_zero_of_no_neighbors G z hG I y.val (fun x hx hAdj => ?_)
  have h := adj_eq_or_disjoint_groups G z hG hM hAdj
  rw [(mem_block G z hG I x).mp hx] at h
  exact h.elim hNe hOverlap

private theorem sum_adj_indicators_mul (x y : V) (a b : ℤ) :
    (∑ v, (if G.Adj v x then a else 0) * (if G.Adj v y then b else 0)) =
      ((commons G x y).card : ℤ) * (a * b) := by
  have hFilter : ((univ : Finset V).filter (fun v => v ∈ commons G x y)) = commons G x y := by
    ext v; simp
  calc
    _ = ∑ v : V, if v ∈ commons G x y then a * b else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y <;>
        simp [mem_commons, G.adj_comm x v, G.adj_comm y v, hx, hy]
    _ = ∑ _v ∈ (univ : Finset V).filter (fun v => v ∈ commons G x y), a * b :=
      (Finset.sum_filter _ _).symm
    _ = _ := by rw [hFilter]; simp

private theorem fan_coord_not_adj_of_not_mem_groups {g : Fin 7} {b : Bool} {x : Outer G z}
    (hg : g ∉ labelGroups G z hG x) :
    ¬ G.Adj (fanCoords G hG z (g, b)).val x.val := by
  intro hAdj
  apply hg
  exact Finset.mem_image.mpr ⟨fanCoords G hG z (g, b),
    (mem_labelsAt G z x.val _).mpr hAdj.symm, fanGroup_coords G z hG g b⟩

private theorem sum_propagatedSign_on_fan_neighborhood {I : Finset (Fin 7)} (hI : I.card = 2)
    (g : Fin 7) (hg : g ∉ I) :
    (∑ v : V, if G.Adj (fanCoords G hG z (g, false)).val v then propagatedSign G z hG I v else 0) = 0 := by
  let a := fanCoords G hG z (g, false)
  have hCommons (x : Outer G z) (hx : x ∈ block G z hG I) :
      (commons G a.val x.val).card = 2 := by
    have hNe : a.val ≠ x.val := fun he =>
      ((mem_exterior G).mp x.property).2 (he ▸ fan_adj G a)
    have hNot : ¬G.Adj a.val x.val := fan_coord_not_adj_of_not_mem_groups G z hG
      (by simpa only [(mem_block G z hG I x).mp hx] using hg)
    rw [commons_card, hG.of_not_adj hNe hNot]
  change (∑ v : V, if G.Adj a.val v then propagatedSign G z hG I v else 0) = 0
  calc
    _ = ∑ v : V, (if G.Adj v a.val then (1 : ℤ) else 0) * propagatedSign G z hG I v := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases h : G.Adj a.val v <;> simp [G.adj_comm v a.val, h]
    _ = ∑ x ∈ block G z hG I, ∑ v : V,
          (if G.Adj v a.val then (1 : ℤ) else 0) *
            (if G.Adj v x.val then paritySign G z hG x else 0) := by
      simp_rw [propagatedSign, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ x ∈ block G z hG I, (2 : ℤ) * paritySign G z hG x := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [sum_adj_indicators_mul G, hCommons x hx]
      simp
    _ = 0 := by rw [← Finset.mul_sum, sum_paritySign_block G z hG hI, mul_zero]

/-- The sum of the transferred signs on one side of a target square,
selected by the label with bit false in group g. -/
def fanSliceSum (I J : Finset (Fin 7)) (g : Fin 7) : ℤ :=
  ∑ x ∈ block G z hG J, if G.Adj (fanCoords G hG z (g, false)).val x.val
    then propagatedSign G z hG I x.val else 0

private theorem fanSliceSum_zero_of_not_mem (I : Finset (Fin 7)) {J : Finset (Fin 7)}
    {g : Fin 7} (hg : g ∉ J) : fanSliceSum G z hG I J g = 0 := by
  refine Finset.sum_eq_zero (fun x hx => if_neg (fan_coord_not_adj_of_not_mem_groups G z hG ?_))
  simpa only [(mem_block G z hG J x).mp hx] using hg

/-- The contributions to each fan label from disjoint target squares cancel. -/
theorem sum_fanSliceSum_zero (hM : FollowsFanPairs G z hG) {I : Finset (Fin 7)}
    (hI : I.card = 2) (g : Fin 7) : (∑ J ∈ disjointGroupPairs I, fanSliceSum G z hG I J g) = 0 := by
  by_cases hg : g ∈ I
  · refine Finset.sum_eq_zero (fun J hJ => fanSliceSum_zero_of_not_mem G z hG I ?_)
    exact fun h => Finset.disjoint_left.mp ((mem_disjointGroupPairs I J).mp hJ).2 h hg
  let e : Outer G z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let supp := (disjointExterior G z hG I).map e
  let term (v : V) := if G.Adj (fanCoords G hG z (g, false)).val v then propagatedSign G z hG I v else 0
  have hZero (v : V) (hv : v ∉ supp) : term v = 0 := by
    by_cases he : v ∈ exterior G z
    · let x : Outer G z := ⟨v, he⟩
      have hNot : ¬Disjoint (labelGroups G z hG x) I := fun hd =>
        hv (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩)
      by_cases hX : labelGroups G z hG x = I
      · have hAdj := fan_coord_not_adj_of_not_mem_groups G z hG (x := x) (b := false)
          (g := g) (by rwa [hX])
        exact if_neg hAdj
      · change (if _ then propagatedSign G z hG I x.val else 0) = 0
        rw [propagatedSign_zero_on_overlapping_block G z hG hM I x hX hNot, ite_self]
    · simp only [term, propagatedSign_zero_off_exterior G z hG hI he, ite_self]
  have hTotal : (∑ v ∈ supp, term v) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ supp) (fun v _ h => hZero v h)]
    exact sum_propagatedSign_on_fan_neighborhood G z hG hI g hg
  have hExterior : (∑ x ∈ disjointExterior G z hG I, term x.val) = 0 := by
    simpa only [supp, Finset.sum_map, e, Function.Embedding.coeFn_mk] using hTotal
  rw [← disjointExterior_eq_biUnion G z hG I,
    Finset.sum_biUnion (blocks_pairwiseDisjoint G z hG _)] at hExterior
  exact hExterior

/-- Target squares with an opposition-changing matching from one source square. -/
def failingTargets (I : Finset (Fin 7)) : Finset (Finset (Fin 7)) := by
  classical
  exact (disjointGroupPairs I).filter (fun J => ¬PreservesOpposition G z hG I J)

theorem mem_failingTargets {I J : Finset (Fin 7)} :
    J ∈ failingTargets G z hG I ↔ J ∈ disjointGroupPairs I ∧ ¬PreservesOpposition G z hG I J := by
  classical
  exact Finset.mem_filter

private theorem fanSliceSum_profile (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hI : I.card = 2) (hJ : J ∈ disjointGroupPairs I) :
    (∀ g, fanSliceSum G z hG I J g = 0 ∨ fanSliceSum G z hG I J g = 2 ∨ fanSliceSum G z hG I J g = -2) ∧
      (J.filter (fun g => fanSliceSum G z hG I J g ≠ 0)).card =
        if J ∈ failingTargets G z hG I then 1 else 0 := by
  have hDis := ((mem_disjointGroupPairs I J).mp hJ).2.symm
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ((mem_disjointGroupPairs I J).mp hJ).1
  let e := blockCoords G z hG i j hij
  let f (p : Bool × Bool) := propagatedSign G z hG I (e p).val.val
  let s := fanSliceSum G z hG I {i, j}
  have hAsSum (g : Fin 7) :
      s g = ∑ p : Bool × Bool, if (g = i ∧ false = p.1) ∨ (g = j ∧ false = p.2) then f p else 0 := by
    change fanSliceSum G z hG I {i, j} g = _
    rw [fanSliceSum, ← Finset.sum_coe_sort (block G z hG {i, j}),
      ← Equiv.sum_comp e (fun x => if G.Adj (fanCoords G hG z (g, false)).val x.val.val
        then propagatedSign G z hG I x.val.val else 0)]
    simp only [e, f, adj_fan_coord_blockCoords G z hG i j hij g false]
  have hRow : s i = f (false, false) + f (false, true) := by
    rw [hAsSum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hij, add_comm]
  have hCol : s j = f (false, false) + f (true, false) := by
    rw [hAsSum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hij.symm, add_comm]
  have hBalance := propagatedSign_balanced G z hG hM hI (Finset.card_pair hij) hDis
  have hSign (p : Bool × Bool) : f p = 1 ∨ f p = -1 := hBalance.1 (e p).val (e p).property
  have hTotal : f (false, false) + f (false, true) + f (true, false) + f (true, true) = 0 := by
    have he : (∑ x ∈ block G z hG {i, j}, propagatedSign G z hG I x.val) = 0 := hBalance.2
    rw [← Finset.sum_coe_sort (block G z hG {i, j}),
      ← Equiv.sum_comp e (fun x => propagatedSign G z hG I x.val.val)] at he
    change (∑ p : Bool × Bool, f p) = 0 at he
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at he
    omega
  have h00 := hSign (false, false)
  have h01 := hSign (false, true)
  have h10 := hSign (true, false)
  have h11 := hSign (true, true)
  have hAtMost : s i = 0 ∨ s j = 0 := by
    rw [hRow, hCol]
    omega
  have hZero : (s i = 0 ∧ s j = 0) ↔ PreservesOpposition G z hG I {i, j} := by
    rw [propagation_alignment_iff G z hG hM hI hDis]
    refine ⟨fun ⟨hr, hc⟩ => ?_, ?_⟩
    · refine ⟨f (false, false), h00, fun x hx => ?_⟩
      obtain ⟨⟨u, v⟩, hp⟩ := e.surjective ⟨x, hx⟩
      have hX : (e (u, v)).val = x := congrArg Subtype.val hp
      rw [← hX]
      change f (u, v) = _
      rw [show paritySign G z hG (e (u, v)).val = bitSign u * bitSign v from
        paritySign_blockCoords G z hG i j hij (u, v)]
      rw [hRow] at hr
      rw [hCol] at hc
      cases u <;> cases v <;> simp [bitSign] <;> omega
    · rintro ⟨a, _, hAlign⟩
      have h (p : Bool × Bool) : f p = a * (bitSign p.1 * bitSign p.2) := by
        have he := hAlign (e p).val (e p).property
        simpa only [e, f, paritySign_blockCoords] using he
      rw [hRow, hCol, h (false, false), h (false, true), h (true, false)]
      simp [bitSign]
  refine ⟨fun g => ?_, ?_⟩
  · by_cases hi : g = i
    · subst g
      change s i = 0 ∨ s i = 2 ∨ s i = -2
      rw [hRow]
      omega
    · by_cases hj : g = j
      · subst g
        change s j = 0 ∨ s j = 2 ∨ s j = -2
        rw [hCol]
        omega
      · exact Or.inl (fanSliceSum_zero_of_not_mem G z hG I (by simp [hi, hj]))
  have hMem : {i, j} ∈ failingTargets G z hG I ↔ ¬PreservesOpposition G z hG I {i, j} :=
    (mem_failingTargets G z hG).trans (and_iff_right hJ)
  change (({i, j} : Finset (Fin 7)).filter (fun g => s g ≠ 0)).card = _
  by_cases hp : PreservesOpposition G z hG I {i, j}
  · obtain ⟨hi, hj⟩ := hZero.mpr hp
    simp [hMem, hp, hi, hj, Finset.filter_insert]
  · rcases hAtMost with hi | hj
    · have hJne : s j ≠ 0 := fun he => hp (hZero.mp ⟨hi, he⟩)
      simp [hMem, hp, hi, hJne, Finset.filter_insert, Finset.filter_singleton]
    · have hIne : s i ≠ 0 := fun he => hp (hZero.mp ⟨he, hj⟩)
      simp [hMem, hp, hIne, hj, Finset.filter_insert, Finset.filter_singleton]

/-- Disjoint target squares with a nonzero contribution to group g. -/
def fanSliceTargets (I : Finset (Fin 7)) (g : Fin 7) : Finset (Finset (Fin 7)) :=
  (disjointGroupPairs I).filter (fun J => fanSliceSum G z hG I J g ≠ 0)

/-- For a fixed group, the nonzero contributions form a set of even size. -/
theorem even_card_fanSliceTargets (hM : FollowsFanPairs G z hG)
    {I : Finset (Fin 7)} (hI : I.card = 2) (g : Fin 7) :
    2 ∣ (fanSliceTargets G z hG I g).card := by
  let targets := fanSliceTargets G z hG I g
  let f (J : Finset (Fin 7)) : ℤ := if fanSliceSum G z hG I J g = 2 then 1 else -1
  have hSub : targets ⊆ disjointGroupPairs I := Finset.filter_subset _ _
  have hSum : (∑ J ∈ targets, fanSliceSum G z hG I J g) = 0 := by
    rw [Finset.sum_subset hSub, sum_fanSliceSum_zero G z hG hM hI g]
    intro J hJ hNot
    by_contra hne
    exact hNot (Finset.mem_filter.mpr ⟨hJ, hne⟩)
  have hTerm (J : Finset (Fin 7)) (hJ : J ∈ targets) : fanSliceSum G z hG I J g = 2 * f J := by
    obtain ⟨hDis, hne⟩ := Finset.mem_filter.mp hJ
    rcases (fanSliceSum_profile G z hG hM hI hDis).1 g with hz | hp | hn
    · exact (hne hz).elim
    · simp [f, hp]
    · norm_num [f, hn]
  have he := Finset.sum_congr rfl hTerm
  rw [hSum, ← Finset.mul_sum] at he
  exact card_even_of_sign_sum_zero targets f
    ⟨fun J _ => by by_cases h : fanSliceSum G z hG I J g = 2 <;> simp [f, h, IsSign], by omega⟩

/-- Every square has an even number of opposition-changing matchings. -/
theorem even_card_failingTargets (hM : FollowsFanPairs G z hG)
    {I : Finset (Fin 7)} (hI : I.card = 2) : 2 ∣ (failingTargets G z hG I).card := by
  classical
  have hSum :
      (∑ g : Fin 7, (fanSliceTargets G z hG I g).card) = (failingTargets G z hG I).card := calc
    _ = ∑ J ∈ disjointGroupPairs I, ((univ : Finset (Fin 7)).filter (fun g => fanSliceSum G z hG I J g ≠ 0)).card :=
      sum_card_filter_flip univ (disjointGroupPairs I) (fun g J => fanSliceSum G z hG I J g ≠ 0)
    _ = ∑ J ∈ disjointGroupPairs I, if J ∈ failingTargets G z hG I then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl (fun J hJ => ?_)
      have hFilter : ((univ : Finset (Fin 7)).filter (fun g => fanSliceSum G z hG I J g ≠ 0)) =
          J.filter (fun g => fanSliceSum G z hG I J g ≠ 0) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by_contra (fun hg => h (fanSliceSum_zero_of_not_mem G z hG I hg)), h⟩, And.right⟩
      rw [hFilter]
      exact (fanSliceSum_profile G z hG hM hI hJ).2
    _ = _ := (Finset.card_eq_sum_ite (Finset.filter_subset _ _)).symm
  rw [← hSum]
  exact Finset.dvd_sum (fun g _ => even_card_fanSliceTargets G z hG hM hI g)

private theorem sum_propagated_products_zero (hM : FollowsFanPairs G z hG)
    {I J : Finset (Fin 7)} (hJ : J.card = 2) (hne : I ≠ J) (hOverlap : ¬ Disjoint I J) :
    (∑ v : V, propagatedSign G z hG I v * propagatedSign G z hG J v) = 0 := by
  simp_rw [propagatedSign, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [Finset.sum_comm]
  have hxI := (mem_block G z hG I x).mp hx
  have hCommons (y : Outer G z) (hy : y ∈ block G z hG J) :
      (commons G x.val y.val).card = 2 := by
    have hyJ := (mem_block G z hG J y).mp hy
    have hxy : x.val ≠ y.val := fun he => hne (hxI.symm.trans
      ((congrArg (labelGroups G z hG) (show x = y from Subtype.ext he)).trans hyJ))
    have hNot : ¬ G.Adj x.val y.val := by
      intro h
      have hd := adj_eq_or_disjoint_groups G z hG hM h
      rw [hxI, hyJ] at hd
      exact hd.elim hne hOverlap
    rw [commons_card, hG.of_not_adj hxy hNot]
  calc
    _ = ∑ y ∈ block G z hG J, 2 * (paritySign G z hG x * paritySign G z hG y) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [sum_adj_indicators_mul G, hCommons y hy]
      norm_num
    _ = 0 := by simp only [← Finset.mul_sum, sum_paritySign_block G z hG hJ, mul_zero]

private theorem union_of_distinct_pairs {S I J : Finset (Fin 7)}
    (hS : S.card = 3) (hI : I ⊆ S) (hJ : J ⊆ S) (hi : I.card = 2) (hj : J.card = 2)
    (hne : I ≠ J) : I ∪ J = S := by
  refine Finset.eq_of_subset_of_card_le (Finset.union_subset hI hJ) ?_
  by_contra h
  have hSmall : (I ∪ J).card ≤ 2 := by omega
  have hFirst : I = I ∪ J := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hSmall.trans_eq hi.symm)
  have hSecond : J = I ∪ J := Finset.eq_of_subset_of_card_le Finset.subset_union_right (hSmall.trans_eq hj.symm)
  exact hne (hFirst.trans hSecond.symm)

private theorem block_correlations_zero (hM : FollowsFanPairs G z hG)
    {S I J : Finset (Fin 7)} (hS : S.card = 3)
    (hi : I ∈ S.powersetCard 2) (hj : J ∈ S.powersetCard 2) (hne : I ≠ J) :
    (∑ K ∈ disjointGroupPairs S, correlation (block G z hG K)
      (fun x => propagatedSign G z hG I x.val) (fun x => propagatedSign G z hG J x.val)) = 0 := by
  obtain ⟨hI, hIc⟩ := Finset.mem_powersetCard.mp hi
  obtain ⟨hJ, hJc⟩ := Finset.mem_powersetCard.mp hj
  have hUnion := union_of_distinct_pairs hS hI hJ hIc hJc hne
  have hOverlap : ¬ Disjoint I J := by
    intro hd
    have hc := Finset.card_union_of_disjoint hd
    rw [hUnion, hS, hIc, hJc] at hc
    omega
  let e : Outer G z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let supp := (disjointExterior G z hG S).map e
  have hZero (v : V) (hv : v ∉ supp) :
      propagatedSign G z hG I v * propagatedSign G z hG J v = 0 := by
    by_cases he : v ∈ exterior G z
    · let x : Outer G z := ⟨v, he⟩
      have hNot : ¬ Disjoint (labelGroups G z hG x) S := fun hd =>
        hv (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩)
      by_cases hX : labelGroups G z hG x = I
      · have hJne : labelGroups G z hG x ≠ J := hX ▸ hne
        have hJover : ¬ Disjoint (labelGroups G z hG x) J := hX ▸ hOverlap
        change propagatedSign G z hG I x.val * propagatedSign G z hG J x.val = 0
        rw [propagatedSign_zero_on_overlapping_block G z hG hM J x hJne hJover, mul_zero]
      · by_cases hY : labelGroups G z hG x = J
        · have hIover : ¬ Disjoint (labelGroups G z hG x) I := hY ▸ (fun h => hOverlap h.symm)
          change propagatedSign G z hG I x.val * propagatedSign G z hG J x.val = 0
          rw [propagatedSign_zero_on_overlapping_block G z hG hM I x hX hIover, zero_mul]
        · by_cases hd : Disjoint (labelGroups G z hG x) I
          · have hJover : ¬ Disjoint (labelGroups G z hG x) J := by
              intro hd'
              apply hNot
              rw [← hUnion, Finset.disjoint_union_right]
              exact ⟨hd, hd'⟩
            change propagatedSign G z hG I x.val * propagatedSign G z hG J x.val = 0
            rw [propagatedSign_zero_on_overlapping_block G z hG hM J x hY hJover, mul_zero]
          · change propagatedSign G z hG I x.val * propagatedSign G z hG J x.val = 0
            rw [propagatedSign_zero_on_overlapping_block G z hG hM I x hX hd, zero_mul]
    · rw [propagatedSign_zero_off_exterior G z hG hIc he, zero_mul]
  have hTotal : (∑ v ∈ supp, propagatedSign G z hG I v * propagatedSign G z hG J v) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ supp) (fun v _ h => hZero v h)]
    exact sum_propagated_products_zero G z hG hM hJc hne hOverlap
  have hExterior : (∑ x ∈ disjointExterior G z hG S,
      propagatedSign G z hG I x.val * propagatedSign G z hG J x.val) = 0 := by
    simpa only [supp, Finset.sum_map, e, Function.Embedding.coeFn_mk] using hTotal
  rw [← disjointExterior_eq_biUnion G z hG S,
    Finset.sum_biUnion (blocks_pairwiseDisjoint G z hG _)] at hExterior
  exact hExterior

private theorem aligned_through_common {X : Type*} {s : Finset X} {p f g : X → ℤ}
    (hf : Aligned s p f) (hg : Aligned s p g) : Aligned s f g := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨b * a, sign_mul hb ha, fun x hx => ?_⟩
  rw [hfa x hx, hgb x hx]
  calc
    _ = b * (a * a) * p x := by rw [sign_sq ha, mul_one]
    _ = _ := by ring

/-- Complementary blocks with an opposition-changing matching to the triple. -/
def badTargets (S : Finset (Fin 7)) : Finset (Finset (Fin 7)) := by
  classical
  exact (disjointGroupPairs S).filter
    (fun K => ∃ I ∈ S.powersetCard 2, ¬ PreservesOpposition G z hG I K)

theorem card_badTargets_ge_two (hM : FollowsFanPairs G z hG)
    (S : Finset (Fin 7)) (hS : S.card = 3) : 2 ≤ (badTargets G z hG S).card := by
  classical
  let Sources := ↥(S.powersetCard 2)
  have hSources : Fintype.card Sources = 3 := by
    change Fintype.card ↥(S.powersetCard 2) = 3
    rw [Fintype.card_coe, Finset.card_powersetCard, hS]
    decide
  let e : Fin 3 ≃ Sources := (Fintype.equivFinOfCardEq hSources).symm
  let I (i : Fin 3) : Finset (Fin 7) := (e i).val
  have hMem (i : Fin 3) : I i ∈ S.powersetCard 2 := (e i).property
  have hInj : Function.Injective I := fun _ _ h => e.injective (Subtype.ext h)
  have hDis (i : Fin 3) (K : Finset (Fin 7)) (hK : K ∈ disjointGroupPairs S) :
      Disjoint (I i) K :=
    (((mem_disjointGroupPairs S K).mp hK).2.mono_right
      (Finset.mem_powersetCard.mp (hMem i)).1).symm
  let p (i : Fin 3) (_K : Finset (Fin 7)) (x : Outer G z) := propagatedSign G z hG (I i) x.val
  have hBalance (i : Fin 3) (K : Finset (Fin 7)) (hK : K ∈ disjointGroupPairs S) :
      BalancedSigns (block G z hG K) (p i K) :=
    propagatedSign_balanced G z hG hM (Finset.mem_powersetCard.mp (hMem i)).2
      ((mem_disjointGroupPairs S K).mp hK).1 (hDis i K hK)
  have hOrth (i j : Fin 3) (hne : i ≠ j) :
      (∑ K ∈ disjointGroupPairs S, correlation (block G z hG K) (p i K) (p j K)) = 0 :=
    block_correlations_zero G z hG hM hS (hMem i) (hMem j) (fun h => hne (hInj h))
  have hSix : (disjointGroupPairs S).card = 6 := by
    norm_num [card_disjointGroupPairs, hS, Nat.choose_two_right]
  refine two_exceptions_in_orthogonal_rows (disjointGroupPairs S) (badTargets G z hG S)
    hSix (block G z hG) (fun K hK => card_block G z hG ((mem_disjointGroupPairs S K).mp hK).1)
    (p 0) (p 1) (p 2) (hBalance 0) (hBalance 1) (hBalance 2)
    (hOrth 0 1 (by decide)) (hOrth 0 2 (by decide)) (hOrth 1 2 (by decide)) ?_
  intro K hK hGood
  have hAlign (i : Fin 3) : Aligned (block G z hG K) (paritySign G z hG) (p i K) := by
    apply propagation_alignment G z hG hM (Finset.mem_powersetCard.mp (hMem i)).2 (hDis i K hK)
    by_contra he
    exact hGood (Finset.mem_filter.mpr ⟨hK, I i, hMem i, he⟩)
  exact ⟨aligned_through_common (hAlign 0) (hAlign 1), aligned_through_common (hAlign 0) (hAlign 2)⟩

/-- Ordered disjoint pairs of square labels whose matching changes opposition. -/
def failingOrderedMatchings : Finset (Finset (Fin 7) × Finset (Fin 7)) := by
  classical
  let pairs := (univ : Finset (Fin 7)).powersetCard 2
  exact (pairs ×ˢ pairs).filter
    (fun p => Disjoint p.1 p.2 ∧ ¬ PreservesOpposition G z hG p.1 p.2)

theorem mem_failingOrderedMatchings (p : Finset (Fin 7) × Finset (Fin 7)) :
    p ∈ failingOrderedMatchings G z hG ↔
      p.1.card = 2 ∧ p.2.card = 2 ∧ Disjoint p.1 p.2 ∧ ¬ PreservesOpposition G z hG p.1 p.2 := by
  simp [failingOrderedMatchings, Finset.mem_powersetCard, and_assoc]

private theorem card_triples_through_pair_avoiding_pair {I K : Finset (Fin 7)}
    (hI : I.card = 2) (hK : K.card = 2) (hDis : Disjoint I K) :
    (((univ : Finset (Fin 7)).powersetCard 3).filter (fun S => I ⊆ S ∧ Disjoint K S)).card = 3 := by
  let remaining := (univ : Finset (Fin 7)) \ K
  have hRewrite : ((univ : Finset (Fin 7)).powersetCard 3).filter (fun S => I ⊆ S ∧ Disjoint K S) =
      (remaining.powersetCard 3).filter (fun S => I ⊆ S) := by
    ext S
    simp only [remaining, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.subset_sdiff]
    exact ⟨fun h => ⟨⟨h.2.2.symm, h.1⟩, h.2.1⟩, fun h => ⟨h.1.2, h.2, h.1.1.symm⟩⟩
  have hSub : I ⊆ remaining := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hDis⟩
  have hSize : remaining.card = 5 := by
    change ((univ : Finset (Fin 7)) \ K).card = 5
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin, hK]
  rw [hRewrite, Finset.card_filter_powersetCard_subset I remaining 3 hSub (by omega), hSize, hI]
  decide

private abbrev fanGroupTriples := (univ : Finset (Fin 7)).powersetCard 3

private theorem card_fanGroupTriples : fanGroupTriples.card = 35 := by
  simpa only [fanGroupTriples, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    (by decide : (7 : ℕ).choose 3 = 35)

/-- Oriented opposition-changing matchings from a pair in S to a pair disjoint from S. -/
def failuresAcross (S : Finset (Fin 7)) : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  (failingOrderedMatchings G z hG).filter (fun p => p.1 ⊆ S ∧ Disjoint p.2 S)

private theorem mem_failuresAcross {I J S : Finset (Fin 7)} :
    (I, J) ∈ failuresAcross G z hG S ↔
      I ∈ S.powersetCard 2 ∧ J ∈ disjointGroupPairs S ∧ ¬PreservesOpposition G z hG I J := by
  constructor
  · intro h
    obtain ⟨hPair, hSub, hDis⟩ := Finset.mem_filter.mp h
    obtain ⟨hI, hJ, _, hFail⟩ := (mem_failingOrderedMatchings G z hG (I, J)).mp hPair
    exact ⟨Finset.mem_powersetCard.mpr ⟨hSub, hI⟩, (mem_disjointGroupPairs S J).mpr ⟨hJ, hDis⟩, hFail⟩
  · rintro ⟨hI, hJ, hFail⟩
    obtain ⟨hSub, hIc⟩ := Finset.mem_powersetCard.mp hI
    obtain ⟨hJc, hDis⟩ := (mem_disjointGroupPairs S J).mp hJ
    exact Finset.mem_filter.mpr ⟨(mem_failingOrderedMatchings G z hG (I, J)).mpr
      ⟨hIc, hJc, (hDis.mono_right hSub).symm, hFail⟩, hSub, hDis⟩

private theorem card_failuresAcross_ge_two (hM : FollowsFanPairs G z hG) {S : Finset (Fin 7)}
    (hS : S.card = 3) : 2 ≤ (failuresAcross G z hG S).card := by
  classical
  have hSub : badTargets G z hG S ⊆ (failuresAcross G z hG S).image Prod.snd := by
    intro K hK
    obtain ⟨hDisj, I, hI, hBad⟩ := Finset.mem_filter.mp hK
    exact Finset.mem_image.mpr ⟨(I, K), (mem_failuresAcross G z hG).mpr ⟨hI, hDisj, hBad⟩, rfl⟩
  exact (card_badTargets_ge_two G z hG hM S hS).trans
    ((Finset.card_le_card hSub).trans Finset.card_image_le)

/-- With exactly two failures across a split, both have the same source square. -/
theorem failuresAcross_same_source_of_card_two (hM : FollowsFanPairs G z hG) {S : Finset (Fin 7)}
    (hS : S.card = 3) (hTwo : (failuresAcross G z hG S).card = 2) :
    ∃ I ∈ S.powersetCard 2, ∀ p ∈ failuresAcross G z hG S, p.1 = I := by
  obtain ⟨⟨I, K⟩, ⟨J, L⟩, _, hSet⟩ := Finset.card_eq_two.mp hTwo
  have hIK : (I, K) ∈ failuresAcross G z hG S := by rw [hSet]; simp
  have hJL : (J, L) ∈ failuresAcross G z hG S := by rw [hSet]; simp
  obtain ⟨hI, hK, hBadI⟩ := (mem_failuresAcross G z hG).mp hIK
  obtain ⟨hJ, _, _⟩ := (mem_failuresAcross G z hG).mp hJL
  have hIJ : I = J := by
    by_contra hNe
    let other := ((S.powersetCard 2).erase I).erase J
    have hJmem : J ∈ (S.powersetCard 2).erase I := Finset.mem_erase.mpr ⟨fun he => hNe he.symm, hJ⟩
    have hOther : other.card = 1 := by
      rw [Finset.card_erase_of_mem hJmem, Finset.card_erase_of_mem hI, Finset.card_powersetCard, hS]
      decide
    obtain ⟨H, hHmem⟩ := Finset.card_pos.mp (by rw [hOther]; decide : 0 < other.card)
    obtain ⟨hHJ, hHmem⟩ := Finset.mem_erase.mp hHmem
    obtain ⟨hHI, hH⟩ := Finset.mem_erase.mp hHmem
    have hGoodH (T : Finset (Fin 7)) (hT : T ∈ disjointGroupPairs S) :
        PreservesOpposition G z hG H T := by
      by_contra hf
      have he := (mem_failuresAcross G z hG).mpr ⟨hH, hT, hf⟩
      rw [hSet] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      exact he.elim (fun h => hHI h.1) (fun h => hHJ h.1)
    have hGoodI (T : Finset (Fin 7)) (hT : T ∈ disjointGroupPairs S) (hTK : T ≠ K) :
        PreservesOpposition G z hG I T := by
      by_contra hf
      have he := (mem_failuresAcross G z hG).mpr ⟨hI, hT, hf⟩
      rw [hSet] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      exact he.elim (fun h => hTK h.2) (fun h => hNe h.1)
    have hDis {U T : Finset (Fin 7)} (hU : U ∈ S.powersetCard 2) (hT : T ∈ disjointGroupPairs S) :
        Disjoint U T :=
      (((mem_disjointGroupPairs S T).mp hT).2.mono_right (Finset.mem_powersetCard.mp hU).1).symm
    let f (U _T : Finset (Fin 7)) (x : Outer G z) := propagatedSign G z hG U x.val
    have hBalance {U : Finset (Fin 7)} (hU : U ∈ S.powersetCard 2)
        (T : Finset (Fin 7)) (hT : T ∈ disjointGroupPairs S) : BalancedSigns (block G z hG T) (f U T) :=
      propagatedSign_balanced G z hG hM (Finset.mem_powersetCard.mp hU).2
        ((mem_disjointGroupPairs S T).mp hT).1 (hDis hU hT)
    have hSize : (disjointGroupPairs S).card = 6 := by
      norm_num [card_disjointGroupPairs, hS, Nat.choose_two_right]
    have hIc := (Finset.mem_powersetCard.mp hI).2
    have hHc := (Finset.mem_powersetCard.mp hH).2
    have hAligned := aligned_everywhere_of_one_exception (disjointGroupPairs S) {K} hSize (by simp)
      (block G z hG) (fun T hT => card_block G z hG ((mem_disjointGroupPairs S T).mp hT).1)
      (f H) (f I) (hBalance hH) (hBalance hI) (block_correlations_zero G z hG hM hS hH hI hHI)
      (fun T hT hTK => aligned_through_common
        (propagation_alignment G z hG hM hHc (hDis hH hT) (hGoodH T hT))
        (propagation_alignment G z hG hM hIc (hDis hI hT)
          (hGoodI T hT (fun he => hTK (Finset.mem_singleton.mpr he)))))
    obtain ⟨a, ha, hRelH⟩ := propagation_alignment G z hG hM hHc (hDis hH hK) (hGoodH K hK)
    obtain ⟨b, hb, hRelI⟩ := hAligned K hK
    apply hBadI
    apply (propagation_alignment_iff G z hG hM hIc (hDis hI hK)).mpr
    refine ⟨b * a, sign_mul hb ha, fun x hx => ?_⟩
    change f I K x = _
    rw [hRelI x hx]
    have he : propagatedSign G z hG H x.val = a * paritySign G z hG x := hRelH x hx
    change b * propagatedSign G z hG H x.val = _
    rw [he, mul_assoc]
  refine ⟨I, hI, fun p hp => ?_⟩
  rw [hSet, Finset.mem_insert, Finset.mem_singleton] at hp
  exact hp.elim (fun he => congrArg Prod.fst he) (fun he => (congrArg Prod.fst he).trans hIJ.symm)

private theorem sum_card_failuresAcross :
    (∑ S ∈ fanGroupTriples, (failuresAcross G z hG S).card) =
      3 * (failingOrderedMatchings G z hG).card := by
  let failures := failingOrderedMatchings G z hG
  let fits (S : Finset (Fin 7)) (p : Finset (Fin 7) × Finset (Fin 7)) :=
    p.1 ⊆ S ∧ Disjoint p.2 S
  calc
    _ = ∑ p ∈ failures, (fanGroupTriples.filter (fun S => fits S p)).card :=
      sum_card_filter_flip fanGroupTriples failures fits
    _ = ∑ _p ∈ failures, (3 : ℕ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      obtain ⟨hI, hJ, hDis, _⟩ := (mem_failingOrderedMatchings G z hG p).mp hp
      exact card_triples_through_pair_avoiding_pair hI hJ hDis
    _ = _ := by simp [failures, Nat.mul_comm]

/-- Each triple requires two ordered failures and each ordered failure
is seen from exactly three triples. -/
theorem card_failingOrderedMatchings_ge_twentyFour (hM : FollowsFanPairs G z hG) :
    24 ≤ (failingOrderedMatchings G z hG).card := by
  have hBound : 70 ≤ 3 * (failingOrderedMatchings G z hG).card := calc
    _ = ∑ _S ∈ fanGroupTriples, (2 : ℕ) := by
      norm_num only [Finset.sum_const, nsmul_eq_mul, card_fanGroupTriples, Nat.cast_id]
    _ ≤ ∑ S ∈ fanGroupTriples, (failuresAcross G z hG S).card :=
      Finset.sum_le_sum (fun S hS => card_failuresAcross_ge_two G z hG hM (Finset.mem_powersetCard.mp hS).2)
    _ = _ := sum_card_failuresAcross G z hG
  omega

private abbrev fanGroupPairs := (univ : Finset (Fin 7)).powersetCard 2

private theorem sum_card_failingTargets :
    (∑ I ∈ fanGroupPairs, (failingTargets G z hG I).card) = (failingOrderedMatchings G z hG).card := by
  let failures := failingOrderedMatchings G z hG
  calc
    _ = ∑ I ∈ fanGroupPairs, (failures.filter (fun p => p.1 = I)).card := by
      refine Finset.sum_congr rfl (fun I hI => ?_)
      have hIc := (Finset.mem_powersetCard.mp hI).2
      have hFiber : failures.filter (fun p => p.1 = I) =
          ({I} : Finset (Finset (Fin 7))) ×ˢ failingTargets G z hG I := by
        ext ⟨J, K⟩
        constructor
        · intro h
          obtain ⟨hFail, hEq⟩ := Finset.mem_filter.mp h
          change J = I at hEq
          subst J
          obtain ⟨_, hKc, hDis, hBad⟩ := (mem_failingOrderedMatchings G z hG (I, K)).mp hFail
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
            (mem_failingTargets G z hG).mpr ⟨(mem_disjointGroupPairs I K).mpr ⟨hKc, hDis.symm⟩, hBad⟩⟩
        · intro h
          obtain ⟨hJI, hK⟩ := Finset.mem_product.mp h
          have hEq : J = I := Finset.mem_singleton.mp hJI
          subst J
          obtain ⟨hDisj, hBad⟩ := (mem_failingTargets G z hG).mp hK
          obtain ⟨hKc, hDis⟩ := (mem_disjointGroupPairs I K).mp hDisj
          exact Finset.mem_filter.mpr
            ⟨(mem_failingOrderedMatchings G z hG (I, K)).mpr ⟨hIc, hKc, hDis.symm, hBad⟩, rfl⟩
      rw [hFiber, Finset.card_product, Finset.card_singleton, one_mul]
    _ = _ := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ((mem_failingOrderedMatchings G z hG p).mp hp).1⟩)).symm

private def groupsWithTwoTargets (I : Finset (Fin 7)) : Finset (Fin 7) :=
  ((univ : Finset (Fin 7)) \ I).filter (fun g =>
    ((failingTargets G z hG I).filter (fun J => g ∉ J)).card = 2)

private theorem card_groupsWithTwoTargets_le (hM : FollowsFanPairs G z hG)
    {I : Finset (Fin 7)} (hI : I.card = 2) :
    (groupsWithTwoTargets G z hG I).card ≤ (failingTargets G z hG I).card := by
  let targets := failingTargets G z hG I
  let groups := groupsWithTwoTargets G z hG I
  obtain ⟨n, hn⟩ := even_card_failingTargets G z hG hM hI
  have hCases : targets.card = 0 ∨ targets.card = 2 ∨ 4 ≤ targets.card := by
    change targets.card = 2 * n at hn
    omega
  rcases hCases with hEmpty | hTwo | hLarge
  · have hZero : targets = ∅ := Finset.card_eq_zero.mp hEmpty
    have hNone : groups = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      have h := (Finset.mem_filter.mp hg).2
      change (targets.filter (fun J => g ∉ J)).card = 2 at h
      simp [hZero] at h
    change groups.card ≤ targets.card
    simp [hNone]
  · obtain ⟨J, K, hJK, hTargets⟩ := Finset.card_eq_two.mp hTwo
    have hJ : J ∈ targets := by rw [hTargets]; simp
    have hK : K ∈ targets := by rw [hTargets]; simp
    obtain ⟨hJc, hJI⟩ := (mem_disjointGroupPairs I J).mp ((mem_failingTargets G z hG).mp hJ).1
    obtain ⟨hKc, hKI⟩ := (mem_disjointGroupPairs I K).mp ((mem_failingTargets G z hG).mp hK).1
    have hUnion : 3 ≤ (J ∪ K).card := by
      by_contra hSmall
      have hJ' : J = J ∪ K := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hK' : K = J ∪ K := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hJK (hJ'.trans hK'.symm)
    have hSize : 5 ≤ (I ∪ (J ∪ K)).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hJI.symm, hKI.symm⟩), hI]
      omega
    have hSub : groups ⊆ (univ : Finset (Fin 7)) \ (I ∪ (J ∪ K)) := by
      intro g hg
      obtain ⟨hgI, hgCount⟩ := Finset.mem_filter.mp hg
      change (targets.filter (fun L => g ∉ L)).card = 2 at hgCount
      have hFilter : targets.filter (fun L => g ∉ L) = targets :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hgCount, hTwo])
      have h' (L : Finset (Fin 7)) (hL : L ∈ targets) : g ∉ L := by
        have hMember : L ∈ targets.filter (fun T => g ∉ T) := hFilter.symm ▸ hL
        exact (Finset.mem_filter.mp hMember).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_union, not_or]
      exact ⟨(Finset.mem_sdiff.mp hgI).2, h' J hJ, h' K hK⟩
    have h := Finset.card_le_card hSub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h
    change groups.card ≤ targets.card
    omega
  · let degree (g : Fin 7) := (targets.filter (fun J => g ∈ J)).card
    have hLocal (g : Fin 7) (hg : g ∈ groups) : 2 ≤ degree g := by
      have hPart := Finset.card_filter_add_card_filter_not (s := targets) (fun J => g ∈ J)
      have hCount := (Finset.mem_filter.mp hg).2
      change (targets.filter (fun J => g ∉ J)).card = 2 at hCount
      change degree g + (targets.filter (fun J => g ∉ J)).card = targets.card at hPart
      omega
    have hSum : (∑ g : Fin 7, degree g) = 2 * targets.card := calc
      _ = ∑ J ∈ targets, ((univ : Finset (Fin 7)).filter (fun g => g ∈ J)).card :=
        sum_card_filter_flip univ targets (fun g J => g ∈ J)
      _ = ∑ _J ∈ targets, (2 : ℕ) := by
        refine Finset.sum_congr rfl (fun J hJ => ?_)
        rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ J)]
        exact ((mem_disjointGroupPairs I J).mp ((mem_failingTargets G z hG).mp hJ).1).1
      _ = _ := by simp [Nat.mul_comm]
    have hBound : 2 * groups.card ≤ 2 * targets.card := calc
      _ = ∑ _g ∈ groups, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ g ∈ groups, degree g := Finset.sum_le_sum hLocal
      _ ≤ ∑ g : Fin 7, degree g := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := hSum
    change groups.card ≤ targets.card
    omega

private theorem card_failuresAcross_eq_avoiding {S I : Finset (Fin 7)} {g : Fin 7}
    (hI : I ∈ S.powersetCard 2) (hS : S = insert g I)
    (hOnly : ∀ p ∈ failuresAcross G z hG S, p.1 = I) :
    (failuresAcross G z hG S).card = ((failingTargets G z hG I).filter (fun J => g ∉ J)).card := by
  have hEq : failuresAcross G z hG S = ({I} : Finset (Finset (Fin 7))) ×ˢ
      ((failingTargets G z hG I).filter (fun J => g ∉ J)) := by
    ext ⟨U, J⟩
    constructor
    · intro he
      have hUI : U = I := hOnly (U, J) he
      subst U
      obtain ⟨_, hJ, hBad⟩ := (mem_failuresAcross G z hG).mp he
      obtain ⟨hJc, hDis⟩ := (mem_disjointGroupPairs S J).mp hJ
      rw [hS, Finset.disjoint_insert_right] at hDis
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr
        ⟨(mem_failingTargets G z hG).mpr ⟨(mem_disjointGroupPairs I J).mpr ⟨hJc, hDis.2⟩, hBad⟩, hDis.1⟩⟩
    · intro he
      obtain ⟨hU, hJ⟩ := Finset.mem_product.mp he
      have hUI : U = I := Finset.mem_singleton.mp hU
      subst U
      obtain ⟨hBadMem, hg⟩ := Finset.mem_filter.mp hJ
      obtain ⟨hDJ, hBad⟩ := (mem_failingTargets G z hG).mp hBadMem
      obtain ⟨hJc, hDis⟩ := (mem_disjointGroupPairs I J).mp hDJ
      have hFinal : Disjoint J S := by rw [hS, Finset.disjoint_insert_right]; exact ⟨hg, hDis⟩
      exact (mem_failuresAcross G z hG).mpr ⟨hI, (mem_disjointGroupPairs S J).mpr ⟨hJc, hFinal⟩, hBad⟩
  rw [hEq, Finset.card_product, Finset.card_singleton, one_mul]

private def splitsWithTwoFailures :=
  fanGroupTriples.filter (fun S => (failuresAcross G z hG S).card = 2)

private theorem card_splitsWithTwoFailures_le (hM : FollowsFanPairs G z hG) :
    (splitsWithTwoFailures G z hG).card ≤ (failingOrderedMatchings G z hG).card := by
  let records := fanGroupPairs.sigma (groupsWithTwoTargets G z hG)
  have hCover : splitsWithTwoFailures G z hG ⊆ records.image (fun p => insert p.2 p.1) := by
    intro S hS
    obtain ⟨hSc, hTwo⟩ := Finset.mem_filter.mp hS
    have hSc := (Finset.mem_powersetCard.mp hSc).2
    obtain ⟨I, hI, hOnly⟩ := failuresAcross_same_source_of_card_two G z hG hM hSc hTwo
    obtain ⟨hIS, hIc⟩ := Finset.mem_powersetCard.mp hI
    have hOne : (S \ I).card = 1 := by rw [Finset.card_sdiff_of_subset hIS, hSc, hIc]
    obtain ⟨g, hDiff⟩ := Finset.card_eq_one.mp hOne
    have hg : g ∉ I := (Finset.mem_sdiff.mp (hDiff.symm ▸ Finset.mem_singleton_self g)).2
    have hInsert : S = insert g I := by
      have he := Finset.sdiff_union_of_subset hIS
      simpa only [hDiff, Finset.singleton_union] using he.symm
    have hGroup : g ∈ groupsWithTwoTargets G z hG I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩, ?_⟩
      rw [← card_failuresAcross_eq_avoiding G z hG hI hInsert hOnly, hTwo]
    exact Finset.mem_image.mpr ⟨⟨I, g⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIc⟩, hGroup⟩, hInsert.symm⟩
  calc
    _ ≤ records.card := (Finset.card_le_card hCover).trans Finset.card_image_le
    _ = ∑ I ∈ fanGroupPairs, (groupsWithTwoTargets G z hG I).card := Finset.card_sigma _ _
    _ ≤ ∑ I ∈ fanGroupPairs, (failingTargets G z hG I).card :=
      Finset.sum_le_sum (fun I hI => card_groupsWithTwoTargets_le G z hG hM (Finset.mem_powersetCard.mp hI).2)
    _ = _ := sum_card_failingTargets G z hG

/-- Fan balance strengthens the global bound to 28 oriented failures. -/
theorem card_failingOrderedMatchings_ge_twentyEight (hM : FollowsFanPairs G z hG) :
    28 ≤ (failingOrderedMatchings G z hG).card := by
  let count (S : Finset (Fin 7)) := (failuresAcross G z hG S).card
  have hLower : 105 ≤ 3 * (failingOrderedMatchings G z hG).card +
        (splitsWithTwoFailures G z hG).card := calc
    _ = ∑ _S ∈ fanGroupTriples, (3 : ℕ) := by
      norm_num only [Finset.sum_const, nsmul_eq_mul, card_fanGroupTriples, Nat.cast_id]
    _ ≤ ∑ S ∈ fanGroupTriples, (count S + if count S = 2 then 1 else 0) := by
      refine Finset.sum_le_sum (fun S hS => ?_)
      have hMin : 2 ≤ count S := card_failuresAcross_ge_two G z hG hM (Finset.mem_powersetCard.mp hS).2
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_card_failuresAcross G z hG]
      exact congrArg _ (Finset.sum_boole (R := ℕ) (fun S => count S = 2) fanGroupTriples)
  have hTwos := card_splitsWithTwoFailures_le G z hG hM
  have hEven : 2 ∣ (failingOrderedMatchings G z hG).card := by
    rw [← sum_card_failingTargets G z hG]
    exact Finset.dvd_sum (fun I hI => even_card_failingTargets G z hG hM (Finset.mem_powersetCard.mp hI).2)
  obtain ⟨n, hn⟩ := hEven
  omega

/-- Unordered disjoint pairs of square labels whose matching changes opposition. -/
def failingMatchings : Finset (Finset (Finset (Fin 7))) :=
  (failingOrderedMatchings G z hG).image (fun p => {p.1, p.2})

private theorem card_orderings_of_failure_le_two (Q : Finset (Finset (Fin 7)))
    (hQ : Q ∈ failingMatchings G z hG) :
    ((failingOrderedMatchings G z hG).filter (fun p => {p.1, p.2} = Q)).card ≤ 2 := by
  classical
  obtain ⟨⟨I, J⟩, _, rfl⟩ := Finset.mem_image.mp hQ
  have hSub : (failingOrderedMatchings G z hG).filter
      (fun p => ({p.1, p.2} : Finset (Finset (Fin 7))) = {I, J}) ⊆
      {(I, J), (J, I)} := by
    intro p hp
    obtain ⟨hpBad, hpPair⟩ := Finset.mem_filter.mp hp
    obtain ⟨hFirst, _, hDis, _⟩ := (mem_failingOrderedMatchings G z hG p).mp hpBad
    have hNe : p.1 ≠ p.2 := by
      intro hEq
      rw [← hEq, disjoint_self] at hDis
      have hEmpty : p.1 = (∅ : Finset (Fin 7)) := hDis
      simp [hEmpty] at hFirst
    have hp₁ : p.1 = I ∨ p.1 = J := by
      have hm : p.1 ∈ ({I, J} : Finset (Finset (Fin 7))) := by rw [← hpPair]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hp₂ : p.2 = I ∨ p.2 = J := by
      have hm : p.2 ∈ ({I, J} : Finset (Finset (Fin 7))) := by rw [← hpPair]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hp₁ with hI | hJ
    · have h : p = (I, J) := Prod.ext hI (hp₂.resolve_left (fun he => hNe (hI.trans he.symm)))
      exact Finset.mem_insert.mpr (Or.inl h)
    · have h : p = (J, I) := Prod.ext hJ (hp₂.resolve_right (fun he => hNe (hJ.trans he.symm)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  calc
    _ ≤ ({(I, J), (J, I)} : Finset (Finset (Fin 7) × Finset (Fin 7))).card := Finset.card_le_card hSub
    _ ≤ ({(J, I)} : Finset (Finset (Fin 7) × Finset (Fin 7))).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

private theorem card_failingOrderedMatchings_le_twice :
    (failingOrderedMatchings G z hG).card ≤ 2 * (failingMatchings G z hG).card := by
  classical
  calc
    _ = ∑ Q ∈ failingMatchings G z hG,
        ((failingOrderedMatchings G z hG).filter (fun p => {p.1, p.2} = Q)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _Q ∈ failingMatchings G z hG, (2 : ℕ) :=
      Finset.sum_le_sum (card_orderings_of_failure_le_two G z hG)
    _ = _ := by simp [Nat.mul_comm]

/-- Under the fan-pair hypothesis, at least twelve distinct matchings
between exterior squares fail to preserve the two opposite pairs. -/
theorem card_failingMatchings_ge_twelve (hM : FollowsFanPairs G z hG) :
    12 ≤ (failingMatchings G z hG).card := by
  have hBound := card_failingOrderedMatchings_le_twice G z hG
  have h := card_failingOrderedMatchings_ge_twentyFour G z hG hM
  omega

/-- At least fourteen matchings change opposition when the fibers follow the fan pairs. -/
theorem card_failingMatchings_ge_fourteen (hM : FollowsFanPairs G z hG) :
    14 ≤ (failingMatchings G z hG).card := by
  have hBound := card_failingOrderedMatchings_le_twice G z hG
  have h := card_failingOrderedMatchings_ge_twentyEight G z hG hM
  omega

end Graph

end

end FloodAsymmetryOpposition
end

section

/-!
# Reducing a symmetric projection by an invariant isotropic space

The image of the induced projection on the quotient of the orthogonal
complement loses twice the rank of the projection on the invariant space.
-/

namespace FloodAsymmetryBinaryProjection

open Matrix Module

noncomputable section

variable {F V I : Type*} [Field F] [Fintype V] [Fintype I]

/-- Ker Tᵀ, where T consists of the indicator columns of the parts. -/
def evenVectors (T : Matrix V I F) : Submodule F (V → F) :=
  LinearMap.ker Tᵀ.mulVecLin

/-- The vectors constant on the parts, restricted to ker Tᵀ. -/
def constantsInEven (T : Matrix V I F) : Submodule F (evenVectors T) :=
  (LinearMap.range T.mulVecLin).comap (evenVectors T).subtype

private theorem evenVectors_preserved (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) :
    ∀ x ∈ evenVectors T, A.mulVecLin x ∈ evenVectors T := by
  have hAdj : Tᵀ * A = Dᵀ * Tᵀ := by
    have h := congrArg Matrix.transpose hD
    simpa only [Matrix.transpose_mul, hA] using h
  intro x hx
  have hx' : Tᵀ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  change Tᵀ *ᵥ (A *ᵥ x) = 0
  rw [Matrix.mulVec_mulVec, hAdj, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]

/-- The projection induced by A on ker Tᵀ modulo the constant vectors. -/
def reducedOperator (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) :
    Module.End F (evenVectors T ⧸ constantsInEven T) :=
  (constantsInEven T).mapQ (constantsInEven T)
    (A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)) (by
      rintro x ⟨y, hy⟩
      refine ⟨D.mulVecLin y, ?_⟩
      change T *ᵥ (D *ᵥ y) = A *ᵥ x.val
      have he : T *ᵥ y = x.val := hy
      rw [← he, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD])

/-- An idempotent remains an idempotent after reduction. -/
theorem reducedOperator_idempotent (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) (hId : A * A = A) :
    reducedOperator A T D hA hD * reducedOperator A T D hA hD = reducedOperator A T D hA hD := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (constantsInEven T).mkQ_surjective q
  let a := A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)
  change (constantsInEven T).mkQ (a (a x)) = (constantsInEven T).mkQ (a x)
  apply congrArg (constantsInEven T).mkQ
  apply Subtype.ext
  change A *ᵥ (A *ᵥ x.val) = A *ᵥ x.val
  rw [Matrix.mulVec_mulVec, hId]

/-- The rank of the reduced projection plus twice the rank on the
constant space equals the rank before reduction. -/
theorem finrank_range_reducedOperator_add_twice (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) (hId : A * A = A) (hIso : Tᵀ * T = 0) :
    finrank F (LinearMap.range (reducedOperator A T D hA hD)) + 2 * (A * T).rank = A.rank := by
  let R := LinearMap.range A.mulVecLin
  let Z := LinearMap.range (A * T).mulVecLin
  let P := LinearMap.range T.mulVecLin
  let E := evenVectors T
  let Q := constantsInEven T
  let a := A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)
  let ρ := Tᵀ.mulVecLin.comp R.subtype
  let S := LinearMap.ker ρ
  have hFix (x : V → F) (hx : x ∈ R) : A *ᵥ x = x := by
    obtain ⟨v, rfl⟩ := hx
    change A *ᵥ (A *ᵥ v) = A *ᵥ v
    rw [Matrix.mulVec_mulVec, hId]
  have hRho : LinearMap.range ρ = LinearMap.range (Tᵀ * A).mulVecLin := by
    change LinearMap.range (Tᵀ.mulVecLin.comp R.subtype) = _
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have hDim : (A * T).rank + finrank F S = A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker ρ
    rw [hRho, ← Matrix.rank] at h
    have hT : (Tᵀ * A).rank = (A * T).rank := by
      simpa only [Matrix.transpose_mul, hA] using Matrix.rank_transpose (A * T)
    rw [hT] at h
    exact h
  have hZR : Z ≤ R := by
    change LinearMap.range (A * T).mulVecLin ≤ _
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range T.mulVecLin A.mulVecLin
  have hZP : Z ≤ P := by
    change LinearMap.range (A * T).mulVecLin ≤ _
    rw [hD, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range D.mulVecLin T.mulVecLin
  have hPE : P ≤ E := by
    change LinearMap.range T.mulVecLin ≤ LinearMap.ker Tᵀ.mulVecLin
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hIso, Matrix.mulVecLin_zero]
  let Zr := Z.comap R.subtype
  have hZS : Zr ≤ S := fun x hx => hPE (hZP hx)
  let i : S →ₗ[F] E :=
    (R.subtype.comp S.subtype).codRestrict E (fun x => x.property)
  let f : S →ₗ[F] (E ⧸ Q) := Q.mkQ.comp i
  have hRange : LinearMap.range f = LinearMap.range (reducedOperator A T D hA hD) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Q.mkQ (i x), ?_⟩
      change Q.mkQ (a (i x)) = Q.mkQ (i x)
      exact congrArg Q.mkQ (Subtype.ext (hFix x.val.val x.val.property))
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Q.mkQ_surjective q
      let y := a x
      have hy : y.val ∈ R := ⟨x.val, rfl⟩
      have he : (⟨y.val, hy⟩ : R) ∈ S := y.property
      exact ⟨⟨⟨y.val, hy⟩, he⟩, rfl⟩
  have hKer : LinearMap.ker f = Zr.comap S.subtype := by
    ext x
    change Q.mkQ (i x) = 0 ↔ x.val.val ∈ Z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x.val.val ∈ P ↔ x.val.val ∈ Z
    refine ⟨?_, fun h => hZP h⟩
    rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have he : T *ᵥ w = x.val.val := hw
    change (A * T) *ᵥ w = x.val.val
    rw [← Matrix.mulVec_mulVec, he, hFix x.val.val x.val.property]
  have hKerRank : finrank F (LinearMap.ker f) = (A * T).rank := by
    rw [hKer]
    exact (Submodule.comapSubtypeEquivOfLe hZS).finrank_eq.trans
      (Submodule.comapSubtypeEquivOfLe hZR).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker (K := F) (V := S) (V₂ := E ⧸ Q) f
  have hRankEq : finrank F (LinearMap.range f) =
      finrank F (LinearMap.range (reducedOperator A T D hA hD)) :=
    congrArg (fun R : Submodule F (E ⧸ Q) => finrank F R) hRange
  have hTotal : finrank F (LinearMap.range (reducedOperator A T D hA hD)) + (A * T).rank = finrank F S :=
    (congrArg₂ Nat.add hRankEq hKerRank).symm.trans h
  calc
    _ = (A * T).rank +
        (finrank F (LinearMap.range (reducedOperator A T D hA hD)) + (A * T).rank) := by
      rw [two_mul]
      ac_rfl
    _ = (A * T).rank + finrank F S := by rw [hTotal]
    _ = _ := hDim

/-- Idempotent matrices with zero products in both orders have additive rank. -/
theorem rank_add_of_orthogonal_idempotents (A B : Matrix V V F)
    (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0) (hBA : B * A = 0) :
    (A + B).rank = A.rank + B.rank := by
  let U := LinearMap.range A.mulVecLin
  let W := LinearMap.range B.mulVecLin
  have hLin : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext (fun x => Matrix.add_mulVec A B x)
  have hRange : LinearMap.range (A + B).mulVecLin = U ⊔ W := by
    apply le_antisymm
    · rw [hLin]
      exact LinearMap.range_add_le _ _
    · apply sup_le
      · rintro _ ⟨x, rfl⟩
        refine ⟨A *ᵥ x, ?_⟩
        change (A + B) *ᵥ (A *ᵥ x) = A *ᵥ x
        rw [Matrix.mulVec_mulVec, Matrix.add_mul, hA, hBA, add_zero]
      · rintro _ ⟨x, rfl⟩
        refine ⟨B *ᵥ x, ?_⟩
        change (A + B) *ᵥ (B *ᵥ x) = B *ᵥ x
        rw [Matrix.mulVec_mulVec, Matrix.add_mul, hAB, hB, zero_add]
  have hDis : Disjoint U W := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hFix : A *ᵥ x = x := by
      obtain ⟨v, rfl⟩ := hx
      change A *ᵥ (A *ᵥ v) = A *ᵥ v
      rw [Matrix.mulVec_mulVec, hA]
    have hZero : A *ᵥ x = 0 := by
      obtain ⟨v, rfl⟩ := hy
      change A *ᵥ (B *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]
    exact hFix.symm.trans hZero
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hDis.eq_bot, finrank_bot, add_zero, ← hRange] at h
  exact h

section Pairing

open LinearMap (BilinForm)

variable [DecidableEq V]

private def coordinateDot : BilinForm F (V → F) :=
  Matrix.toLinearMap₂' F (1 : Matrix V V F)

private theorem coordinateDot_apply (x y : V → F) : coordinateDot x y = x ⬝ᵥ y := by
  rw [coordinateDot, Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]

private theorem coordinateDot_symm : (coordinateDot (F := F) (V := V)).IsSymm := by
  apply LinearMap.BilinForm.isSymm_def.mpr
  intro x y
  rw [coordinateDot_apply, coordinateDot_apply, dotProduct_comm]

private theorem coordinateDot_nondegenerate : (coordinateDot (F := F) (V := V)).Nondegenerate := by
  have h : (coordinateDot (F := F) (V := V)).SeparatingLeft := by
    intro x hx
    funext i
    have he := hx (Pi.single i 1)
    rw [coordinateDot_apply, dotProduct_single, mul_one] at he
    exact he
  refine ⟨h, fun x hx => h x (fun y => ?_)⟩
  exact (LinearMap.BilinForm.isSymm_def.mp coordinateDot_symm x y).trans (hx y)

omit [DecidableEq V] in
private theorem dotProduct_mulVec_left (T : Matrix V I F) (x : I → F) (y : V → F) :
    (T *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Tᵀ *ᵥ y) := by
  calc
    _ = y ⬝ᵥ (T *ᵥ x) := dotProduct_comm _ _
    _ = (Tᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = _ := dotProduct_comm _ _

private theorem evenVectors_eq_orthogonal (T : Matrix V I F) :
    evenVectors T = coordinateDot.orthogonal (LinearMap.range T.mulVecLin) := by
  classical
  ext x
  constructor
  · intro hx
    rintro _ ⟨y, rfl⟩
    have h : Tᵀ *ᵥ x = 0 := hx
    change coordinateDot (T *ᵥ y) x = 0
    rw [coordinateDot_apply, dotProduct_mulVec_left, h, dotProduct_zero]
  · intro hx
    change Tᵀ *ᵥ x = 0
    funext i
    have he := hx (T *ᵥ Pi.single i 1) ⟨Pi.single i 1, rfl⟩
    rw [coordinateDot_apply, dotProduct_mulVec_left, single_dotProduct, one_mul] at he
    exact he

/-- The ordinary dot product descends to the quotient of ker Tᵀ by its
intersection with range T. -/
def quotientDot (T : Matrix V I F) : BilinForm F (evenVectors T ⧸ constantsInEven T) := by
  let b := coordinateDot.restrict (evenVectors T)
  have hZero (x : evenVectors T) (hx : x ∈ constantsInEven T) (y : evenVectors T) : b x y = 0 := by
    obtain ⟨u, hu⟩ := hx
    have he : T *ᵥ u = x.val := hu
    have hy : Tᵀ *ᵥ y.val = 0 := y.property
    change coordinateDot x.val y.val = 0
    rw [coordinateDot_apply, ← he, dotProduct_mulVec_left, hy, dotProduct_zero]
  refine b.liftQ₂ (constantsInEven T) (constantsInEven T) ?_ ?_
  · intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    exact hZero x hx y
  · intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    change coordinateDot y.val x.val = 0
    rw [LinearMap.BilinForm.isSymm_def.mp coordinateDot_symm]
    exact hZero x hx y

@[simp] theorem quotientDot_mkQ (T : Matrix V I F) (x y : evenVectors T) :
    quotientDot T ((constantsInEven T).mkQ x) ((constantsInEven T).mkQ y) = x.val ⬝ᵥ y.val := by
  change coordinateDot x.val y.val = _
  exact coordinateDot_apply _ _

theorem quotientDot_comm (T : Matrix V I F) (x y : evenVectors T ⧸ constantsInEven T) :
    quotientDot T x y = quotientDot T y x := by
  obtain ⟨a, rfl⟩ := (constantsInEven T).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (constantsInEven T).mkQ_surjective y
  simp only [quotientDot_mkQ, dotProduct_comm a.val b.val]

theorem quotientDot_nondegenerate (T : Matrix V I F) : (quotientDot T).Nondegenerate := by
  have h : (quotientDot T).SeparatingLeft := by
    intro x hx
    obtain ⟨v, rfl⟩ := (constantsInEven T).mkQ_surjective x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change v.val ∈ LinearMap.range T.mulVecLin
    have hOrthogonal : LinearMap.range T.mulVecLin = coordinateDot.orthogonal (evenVectors T) := by
      rw [evenVectors_eq_orthogonal T]
      exact (LinearMap.BilinForm.orthogonal_orthogonal
        coordinateDot_nondegenerate coordinateDot_symm.isRefl _).symm
    rw [hOrthogonal]
    intro w hw
    have he := hx ((constantsInEven T).mkQ ⟨w, hw⟩)
    rw [quotientDot_mkQ] at he
    exact (coordinateDot_apply w v.val).trans ((dotProduct_comm w v.val).trans he)
  exact ⟨h, fun x hx => h x (fun y => (quotientDot_comm T x y).trans (hx y))⟩

/-- Evaluate the reduced pairing on two representatives before passing
to the quotient. -/
theorem quotientDot_reducedOperator_mkQ (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) (x y : evenVectors T) :
    quotientDot T (reducedOperator A T D hA hD ((constantsInEven T).mkQ x))
        ((constantsInEven T).mkQ y) = (A *ᵥ x.val) ⬝ᵥ y.val := by
  let a := A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)
  change quotientDot T ((constantsInEven T).mkQ (a x)) ((constantsInEven T).mkQ y) = _
  exact quotientDot_mkQ _ _ _

/-- Evaluate the form on two projected representatives. -/
theorem quotientDot_reducedOperator_mkQ_both (A : Matrix V V F) (T : Matrix V I F)
    (D : Matrix I I F) (hA : Aᵀ = A) (hD : A * T = T * D) (x y : evenVectors T) :
    quotientDot T (reducedOperator A T D hA hD ((constantsInEven T).mkQ x))
        (reducedOperator A T D hA hD ((constantsInEven T).mkQ y)) =
      (A *ᵥ x.val) ⬝ᵥ (A *ᵥ y.val) := by
  let a := A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)
  change quotientDot T ((constantsInEven T).mkQ (a x)) ((constantsInEven T).mkQ (a y)) = _
  exact quotientDot_mkQ _ _ _

theorem quotientDot_reducedOperator (A : Matrix V V F) (T : Matrix V I F) (D : Matrix I I F)
    (hA : Aᵀ = A) (hD : A * T = T * D) (x y : evenVectors T ⧸ constantsInEven T) :
    quotientDot T (reducedOperator A T D hA hD x) y =
      quotientDot T x (reducedOperator A T D hA hD y) := by
  obtain ⟨v, rfl⟩ := (constantsInEven T).mkQ_surjective x
  obtain ⟨w, rfl⟩ := (constantsInEven T).mkQ_surjective y
  let a := A.mulVecLin.restrict (evenVectors_preserved A T D hA hD)
  change quotientDot T ((constantsInEven T).mkQ (a v)) ((constantsInEven T).mkQ w) =
    quotientDot T ((constantsInEven T).mkQ v) ((constantsInEven T).mkQ (a w))
  simp only [quotientDot_mkQ]
  change (A *ᵥ v.val) ⬝ᵥ w.val = v.val ⬝ᵥ (A *ᵥ w.val)
  rw [dotProduct_mulVec_left, hA]

/-- A self-adjoint idempotent has nondegenerate image under a
nondegenerate symmetric form. -/
theorem nondegenerate_restrict_range_of_self_adjoint {W : Type*} [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (p : Module.End F W) (hp : p * p = p) (hadj : ∀ x y, B (p x) y = B x (p y)) :
    (B.restrict (LinearMap.range p)).Nondegenerate := by
  have h : (B.restrict (LinearMap.range p)).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    change x.val = 0
    apply hB.1 x.val
    intro y
    obtain ⟨v, hv⟩ := x.property
    have hFix : p x.val = x.val := by
      rw [← hv]
      exact congrArg (fun a : Module.End F W => a v) hp
    calc
      _ = B (p x.val) y := by rw [hFix]
      _ = B x.val (p y) := hadj _ _
      _ = 0 := hx ⟨p y, ⟨y, rfl⟩⟩
  refine ⟨h, fun x hx => h x (fun y => ?_)⟩
  exact (LinearMap.BilinForm.isSymm_def.mp hs x.val y.val).trans (hx y)

end Pairing

end

end FloodAsymmetryBinaryProjection
end

section

/-!
# The planes indexed by pairs of fan groups

Three planes at a common group are independent: the other two indices
detect each summand by a nondegenerate pairing. Their span is already
maximal isotropic in dimension twelve.
-/

namespace FloodAsymmetryBinaryPlanes

open Module LinearMap
open LinearMap (BilinForm)

noncomputable section

abbrev PairIndex := ↥((Finset.univ : Finset (Fin 7)).powersetCard 2)

def pairOf {i j : Fin 7} (h : i ≠ j) : PairIndex :=
  ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h⟩⟩

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

variable (L : PairIndex → Submodule F U)

/-- The span of the planes whose pair labels contain g. -/
def groupSpan (g : Fin 7) : Submodule F U :=
  ⨆ I : PairIndex, ⨆ _ : g ∈ I.val, L I

theorem le_groupSpan (g : Fin 7) (I : PairIndex) (h : g ∈ I.val) :
    L I ≤ groupSpan L g :=
  (le_iSup (fun _ : g ∈ I.val => L I) h).trans
    (le_iSup (fun J : PairIndex => ⨆ _ : g ∈ J.val, L J) I)

variable (B : BilinForm F U)

variable (hZero : ∀ I J : PairIndex, ¬Disjoint I.val J.val →
  ∀ x ∈ L I, ∀ y ∈ L J, B x y = 0)
variable (hSeparate : ∀ I J : PairIndex, Disjoint I.val J.val →
  ∀ x ∈ L I, (∀ y ∈ L J, B x y = 0) → x = 0)

include hZero in
theorem groupSpan_isotropic (hs : B.IsSymm) (g : Fin 7) :
    groupSpan L g ≤ B.orthogonal (groupSpan L g) := by
  have h (I : PairIndex) (hi : g ∈ I.val) : groupSpan L g ≤ B.orthogonal (L I) := by
    refine iSup_le (fun J => iSup_le (fun hj => ?_))
    intro y hy x hx
    exact hZero I J (fun hd => Finset.disjoint_left.mp hd hi hj) x hx y hy
  refine iSup_le (fun I => iSup_le (fun hi => ?_))
  intro x hx y hy
  exact (BilinForm.isSymm_def.mp hs y x).trans (h I hi hy x hx)

include hZero hSeparate in
private theorem detected_component_zero
    {g a b c : Fin 7} (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : U} (hx : x ∈ L (pairOf hga)) (hy : y ∈ L (pairOf hgb))
    (hz : z ∈ L (pairOf hgc))
    (h : ∀ t ∈ L (pairOf hbc), B (x + y + z) t = 0) : x = 0 := by
  have hDis : Disjoint (pairOf hga).val (pairOf hbc).val := by
    change Disjoint ({g, a} : Finset (Fin 7)) {b, c}
    refine Finset.disjoint_left.mpr ?_
    intro t ht hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht hc
    rcases ht with rfl | rfl
    · exact hc.elim hgb hgc
    · exact hc.elim hab hac
  have hY : ¬Disjoint (pairOf hgb).val (pairOf hbc).val := fun hd =>
    (Finset.disjoint_left.mp hd) (a := b) (by simp [pairOf]) (by simp [pairOf])
  have hZ : ¬Disjoint (pairOf hgc).val (pairOf hbc).val := fun hd =>
    (Finset.disjoint_left.mp hd) (a := c) (by simp [pairOf]) (by simp [pairOf])
  apply hSeparate (pairOf hga) (pairOf hbc) hDis x hx
  intro t ht
  have he := h t ht
  simpa only [map_add, LinearMap.add_apply, hZero _ _ hY y hy t ht, hZero _ _ hZ z hz t ht, add_zero] using he

include hZero hSeparate in
/-- Any three planes at a group have independent summands. -/
theorem three_components_eq_zero {g a b c : Fin 7}
    (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x y z : U} (hx : x ∈ L (pairOf hga)) (hy : y ∈ L (pairOf hgb)) (hz : z ∈ L (pairOf hgc))
    (hsum : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hX := detected_component_zero L B hZero hSeparate hga hgb hgc hab hac hbc
    hx hy hz (fun t _ => by rw [hsum]; simp)
  have hySum : y + x + z = 0 := by rwa [add_comm y x]
  have hY := detected_component_zero L B hZero hSeparate hgb hga hgc hab.symm hbc hac
    hy hx hz (fun t _ => by rw [hySum]; simp)
  have hzSum : z + x + y = 0 := by
    calc _ = x + y + z := by abel
         _ = 0 := hsum
  have hZ := detected_component_zero L B hZero hSeparate hgc hga hgb hac.symm hbc.symm hab
    hz hx hy (fun t _ => by rw [hzSum]; simp)
  exact ⟨hX, hY, hZ⟩

variable [FiniteDimensional F U]
variable (hPlane : ∀ I, finrank F (L I) = 2)

include hZero hSeparate hPlane in
theorem finrank_three_at_group
    {g a b c : Fin 7} (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    finrank F ((L (pairOf hga) ⊔ L (pairOf hgb)) ⊔ L (pairOf hgc) : Submodule F U) = 6 := by
  let X := L (pairOf hga)
  let Y := L (pairOf hgb)
  let Z := L (pairOf hgc)
  let f : X × Y × Z →ₗ[F] U :=
    { toFun := fun t => t.1.val + t.2.1.val + t.2.2.val
      map_add' := by intro x y; simp; abel
      map_smul' := by intro r x; simp [smul_add] }
  have hInj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro t ht
    have hsum : t.1.val + t.2.1.val + t.2.2.val = 0 := ht
    obtain ⟨hx, hy, hz⟩ := three_components_eq_zero L B hZero hSeparate hga hgb hgc hab hac hbc
      t.1.property t.2.1.property t.2.2.property hsum
    exact Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) (Subtype.ext hz))
  have hRange : LinearMap.range f = (X ⊔ Y) ⊔ Z := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact Submodule.mem_sup.mpr ⟨t.1.val + t.2.1.val,
        Submodule.mem_sup.mpr ⟨t.1.val, t.1.property, t.2.1.val, t.2.1.property, rfl⟩,
        t.2.2.val, t.2.2.property, rfl⟩
    · intro hx
      obtain ⟨a', ha', c', hc', hsum⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ha'
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩, ⟨c', hc'⟩), ?_⟩
      change u + v + c' = x
      rw [he, hsum]
  change finrank F ((X ⊔ Y) ⊔ Z : Submodule F U) = 6
  rw [← hRange, LinearMap.finrank_range_of_inj hInj, Module.finrank_prod, Module.finrank_prod]
  change finrank F (L (pairOf hga)) + (finrank F (L (pairOf hgb)) + finrank F (L (pairOf hgc))) = 6
  rw [hPlane, hPlane, hPlane]

private theorem three_outside (g : Fin 7) :
    ∃ a b c : Fin 7, g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let s := (Finset.univ : Finset (Fin 7)).erase g
  have hs : 3 ≤ s.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨q, hSub, hc⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
  have hNe (x : Fin 7) (hx : x ∈ ({a, b, c} : Finset (Fin 7))) : g ≠ x :=
    (Finset.mem_erase.mp (hSub hx)).1.symm
  exact ⟨a, b, c, hNe a (by simp), hNe b (by simp), hNe c (by simp), hab, hac, hbc⟩

variable (hB : B.Nondegenerate) (hs : B.IsSymm) (hDim : finrank F U = 12)

include hZero hB hs hDim in
private theorem finrank_groupSpan_le (g : Fin 7) : finrank F (groupSpan L g) ≤ 6 := by
  have h := Submodule.finrank_mono (groupSpan_isotropic L B hZero hs g)
  rw [BilinForm.finrank_orthogonal hB, hDim] at h
  omega

include hZero hSeparate hPlane hB hs hDim in
/-- Any three of the planes through a group span all six dimensions. -/
theorem groupSpan_eq_three
    {g a b c : Fin 7} (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    groupSpan L g = (L (pairOf hga) ⊔ L (pairOf hgb)) ⊔ L (pairOf hgc) := by
  have hLe (i : Fin 7) (hi : g ≠ i) : L (pairOf hi) ≤ groupSpan L g :=
    le_groupSpan L g (pairOf hi) (by simp [pairOf])
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le (sup_le (hLe a hga) (hLe b hgb)) (hLe c hgc))
  rw [finrank_three_at_group L B hZero hSeparate hPlane hga hgb hgc hab hac hbc]
  exact finrank_groupSpan_le L B hZero hB hs hDim g

include hZero hSeparate hPlane hB hs hDim in
theorem finrank_groupSpan (g : Fin 7) : finrank F (groupSpan L g) = 6 := by
  obtain ⟨a, b, c, hga, hgb, hgc, hab, hac, hbc⟩ := three_outside g
  rw [groupSpan_eq_three L B hZero hSeparate hPlane hB hs hDim hga hgb hgc hab hac hbc,
    finrank_three_at_group L B hZero hSeparate hPlane hga hgb hgc hab hac hbc]

include hZero hSeparate hPlane hB hs hDim in
/-- The spans for two distinct groups meet in the plane of their pair. -/
theorem groupSpan_inf_eq_pair {g h : Fin 7} (hgh : g ≠ h) :
    groupSpan L g ⊓ groupSpan L h = L (pairOf hgh) := by
  let s := ((Finset.univ : Finset (Fin 7)).erase g).erase h
  have hh : h ∈ (Finset.univ : Finset (Fin 7)).erase g := Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_univ _⟩
  have hc : 1 < s.card := by
    rw [Finset.card_erase_of_mem hh, Finset.card_erase_of_mem (Finset.mem_univ g),
      Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have hha : h ≠ a := (Finset.mem_erase.mp ha).1.symm
  have hhb : h ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hga : g ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm
  have hgb : g ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1.symm
  apply le_antisymm
  · rintro x ⟨hxG, hxH⟩
    rw [groupSpan_eq_three L B hZero hSeparate hPlane hB hs hDim hgh hga hgb hha hhb hab] at hxG
    obtain ⟨u, hu, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hxG
    obtain ⟨x₀, hx₀, x₁, hx₁, h01⟩ := Submodule.mem_sup.mp hu
    have he : x₀ + x₁ + x₂ = x := by rw [h01, hsum]
    have hTest {k : Fin 7} (hk : h ≠ k) (t : U) (ht : t ∈ L (pairOf hk)) : B x t = 0 := by
      have hInside := le_groupSpan L h (pairOf hk) (by simp [pairOf])
      exact groupSpan_isotropic L B hZero hs h (hInside ht) x hxH
    have h₁ := detected_component_zero L B hZero hSeparate hga hgh hgb hha.symm hab hhb
      hx₁ hx₀ hx₂ (fun t ht => by
        rw [add_comm x₁ x₀, he]
        exact hTest hhb t ht)
    have h₂ := detected_component_zero L B hZero hSeparate hgb hgh hga hhb.symm hab.symm hha
      hx₂ hx₀ hx₁ (fun t ht => by
        have h : x₂ + x₀ + x₁ = x := by rw [← he]; abel
        rw [h]
        exact hTest hha t ht)
    simp only [h₁, h₂, add_zero] at he
    simpa only [← he] using hx₀
  · exact le_inf (le_groupSpan L g (pairOf hgh) (by simp [pairOf]))
      (le_groupSpan L h (pairOf hgh) (by simp [pairOf]))

end

section BinaryParity

noncomputable section

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev F₂ := ZMod 2

private theorem natCard_binarySpace (M : Type*) [AddCommGroup M] [Module F₂ M]
    [FiniteDimensional F₂ M] : Nat.card M = 2 ^ finrank F₂ M := by
  rw [Nat.card_congr (Module.finBasis F₂ M).equivFun.toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, ZMod.card]

private theorem natCard_one_fiber {M : Type*} [AddCommGroup M] [Module F₂ M] [FiniteDimensional F₂ M]
    (l : M →ₗ[F₂] F₂) (hl : l ≠ 0) : Nat.card {v : M // l v = 1} = 2 ^ (finrank F₂ M - 1) := by
  have hNonzero : ∃ x, l x ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext (fun x => h x))
  obtain ⟨v, hv⟩ := hNonzero
  let u := (l v)⁻¹ • v
  have hu : l u = 1 := by
    dsimp only [u]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  let e : {x : M // l x = 1} ≃ ↥(LinearMap.ker l) :=
    { toFun := fun x => ⟨x.val - u, LinearMap.mem_ker.mpr (by rw [map_sub, x.property, hu, sub_self])⟩
      invFun := fun x => ⟨x.val + u, by rw [map_add, LinearMap.mem_ker.mp x.property, hu, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
  have hSurj : Function.Surjective l := fun a => ⟨a • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩
  have hRank := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self] at hRank
  have hKer : finrank F₂ (LinearMap.ker l) = finrank F₂ M - 1 := by omega
  rw [Nat.card_congr e, natCard_binarySpace, hKer]

/-- The indices of the planes on which a linear functional vanishes. -/
def annihilatedPlanes {M I : Type*} [AddCommGroup M] [Module F₂ M] [Fintype I]
    (L : I → Submodule F₂ M) (l : M →ₗ[F₂] F₂) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => L i ≤ LinearMap.ker l)

@[simp] theorem mem_annihilatedPlanes {M I : Type*} [AddCommGroup M] [Module F₂ M] [Fintype I]
    (L : I → Submodule F₂ M) (l : M →ₗ[F₂] F₂) (i : I) :
    i ∈ annihilatedPlanes L l ↔ L i ≤ LinearMap.ker l := by
  classical
  simp [annihilatedPlanes]

/-- For six planes in a six-dimensional binary space, if any three span
directly, a nonzero linear functional annihilates either zero or two planes.
A single annihilated plane would give five disjoint sets of eight vectors
in the affine fiber of size thirty-two. -/
theorem card_annihilated_planes_zero_or_two {M I : Type*} [AddCommGroup M] [Module F₂ M]
    [FiniteDimensional F₂ M] [Fintype I]
    (hDim : finrank F₂ M = 6) (hI : Fintype.card I = 6)
    (L : I → Submodule F₂ M) (hPlane : ∀ i, finrank F₂ (L i) = 2)
    (hSpan : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → (L i ⊔ L j) ⊔ L k = ⊤)
    (hDirect : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      ∀ {x y z : M}, x ∈ L i → y ∈ L j → z ∈ L k → x + y + z = 0 →
        x = 0 ∧ y = 0 ∧ z = 0)
    (l : M →ₗ[F₂] F₂) (hl : l ≠ 0) :
    let n := (annihilatedPlanes L l).card
    n = 0 ∨ n = 2 := by
  classical
  let silent := annihilatedPlanes L l
  change silent.card = 0 ∨ silent.card = 2
  have hSilent (i : I) : i ∈ silent ↔ L i ≤ LinearMap.ker l := mem_annihilatedPlanes L l i
  have hTwo : silent.card ≤ 2 := by
    by_contra! hn
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ silent.card by omega)
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hc
    have hLe : (L i ⊔ L j) ⊔ L k ≤ LinearMap.ker l :=
      sup_le (sup_le ((hSilent i).mp (hs (by simp))) ((hSilent j).mp (hs (by simp))))
        ((hSilent k).mp (hs (by simp)))
    rw [hSpan i j k hij hik hjk] at hLe
    exact hl (LinearMap.ker_eq_top.mp (top_le_iff.mp hLe))
  have hNotOne : silent.card ≠ 1 := by
    intro hn
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hn
    have hpSilent : L p ≤ LinearMap.ker l := (hSilent p).mp (by rw [hp]; simp)
    let Other := {i : I // i ≠ p}
    let Fib (i : I) := {x : L i // l x.val = 1}
    let Domain := Σ i : Other, L p × Fib i.val
    have hRes (i : Other) : l.comp (L i.val).subtype ≠ 0 := by
      intro he
      have hi : L i.val ≤ LinearMap.ker l := by
        intro x hx
        exact LinearMap.mem_ker.mpr
          (congrArg (fun m : L i.val →ₗ[F₂] F₂ => m ⟨x, hx⟩) he)
      exact i.property (Finset.mem_singleton.mp (hp ▸ (hSilent i.val).mpr hi))
    let push (t : Domain) : {x : M // l x = 1} :=
      ⟨t.2.1.val + t.2.2.val.val, by
        rw [map_add, LinearMap.mem_ker.mp (hpSilent t.2.1.property), t.2.2.property, zero_add]⟩
    have hPair (i : Other) {x y : M} (hx : x ∈ L p) (hy : y ∈ L i.val) (he : x + y = 0) :
        x = 0 ∧ y = 0 := by
      let s := (Finset.univ : Finset I) \ {p, i.val}
      have hCard : s.card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair i.property.symm,
          Finset.card_univ, hI]
      have hPos : 0 < s.card := by rw [hCard]; norm_num
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hPos
      have hk' : k ∉ ({p, i.val} : Finset I) := (Finset.mem_sdiff.mp hk).2
      have hpk : p ≠ k := fun he => hk' (by simp [← he])
      have hik : i.val ≠ k := fun he => hk' (by simp [← he])
      obtain ⟨hx₀, hy₀, _⟩ := hDirect p i.val k i.property.symm hpk hik hx hy (L k).zero_mem
        (by simpa only [add_zero] using he)
      exact ⟨hx₀, hy₀⟩
    have hInj : Function.Injective push := by
      rintro ⟨i, u, x⟩ ⟨j, v, y⟩ he
      have huv : u.val + x.val.val = v.val + y.val.val := congrArg Subtype.val he
      by_cases hij : i = j
      · subst j
        have hDiff : (u.val - v.val) + (x.val.val - y.val.val) = 0 := by
          calc _ = (u.val + x.val.val) - (v.val + y.val.val) := by abel
               _ = 0 := sub_eq_zero.mpr huv
        obtain ⟨hU, hX⟩ := hPair i ((L p).sub_mem u.property v.property)
          ((L i.val).sub_mem x.val.property y.val.property) hDiff
        have hu : u = v := Subtype.ext (sub_eq_zero.mp hU)
        have hx : x = y := Subtype.ext (Subtype.ext (sub_eq_zero.mp hX))
        exact Sigma.ext rfl (heq_of_eq (Prod.ext hu hx))
      · have hDiff : (u.val - v.val) + x.val.val + (-y.val.val) = 0 := by
          calc _ = (u.val + x.val.val) - (v.val + y.val.val) := by abel
               _ = 0 := sub_eq_zero.mpr huv
        obtain ⟨_, hx, _⟩ := hDirect p i.val j.val i.property.symm j.property.symm
          (fun h => hij (Subtype.ext h)) ((L p).sub_mem u.property v.property) x.val.property
          ((L j.val).neg_mem y.val.property) hDiff
        have hOne := x.property
        rw [hx, map_zero] at hOne
        exact (zero_ne_one hOne).elim
    letI : Finite M := Finite.of_injective (Module.finBasis F₂ M).equivFun
      (Module.finBasis F₂ M).equivFun.injective
    have hOther : Fintype.card Other = 5 := by
      change Fintype.card {i : I // i ≠ p} = 5
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hI]
    have hDom : Nat.card Domain = 40 := by
      change Nat.card (Σ i : Other, L p × Fib i.val) = 40
      rw [Nat.card_sigma]
      have hTerm (i : Other) : Nat.card (L p × Fib i.val) = 8 := by
        rw [Nat.card_prod, natCard_binarySpace, hPlane p]
        change 2 ^ 2 * Nat.card {x : L i.val // (l.comp (L i.val).subtype) x = 1} = _
        rw [natCard_one_fiber _ (hRes i), hPlane i.val]
        norm_num
      simp [hTerm, hOther]
    have hBound := Nat.card_le_card_of_injective push hInj
    rw [hDom, natCard_one_fiber l hl, hDim] at hBound
    omega
  omega

end

end BinaryParity

end FloodAsymmetryBinaryPlanes
end

section

/-!
# Seidel rank in the four-sheet exterior cover

The shifted exterior adjacency has an equitable quotient on the 21
blocks of size four. Its rational rank splits off a full-rank quotient.
After reduction modulo seven the quotient factors through seven group
coordinates.
-/

namespace FloodAsymmetryFiberRank

open Matrix Module
open FloodGraphFoundation FloodAsymmetryRootCount FloodAsymmetryRootFrame FloodAsymmetryFiberCover
open FloodAsymmetrySharedTriangles (K seidel)
open FloodAsymmetryRankReduction (rank_mod_le_rank_rat scaledGram scaledGram_rank_rat)
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private def pairSets : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powersetCard 2
private abbrev GroupPair := ↥pairSets

private theorem card_groupPair (I : GroupPair) : I.val.card = 2 :=
  (Finset.mem_powersetCard.mp I.property).2

private theorem card_groupPairs : Fintype.card GroupPair = 21 := by
  rw [Fintype.card_coe, pairSets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private def allOnes (R m n : Type*) [One R] : Matrix m n R := Matrix.of (fun _ _ => 1)

private def groupIncidence (R : Type*) [CommRing R] : Matrix (Fin 7) GroupPair R :=
  Matrix.of (fun g I => if g ∈ I.val then 1 else 0)

private def pairShift (R : Type*) [CommRing R] : Matrix GroupPair GroupPair R :=
  (7 : R) • 1 + allOnes R GroupPair GroupPair - (groupIncidence R)ᵀ * groupIncidence R

private theorem pairShift_transpose (R : Type*) [CommRing R] : (pairShift R)ᵀ = pairShift R := by
  rw [pairShift, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

private theorem card_pairs_containing (s : Finset (Fin 7)) (hs : s.card ≤ 2) :
    (pairSets.filter (fun I => s ⊆ I)).card = (7 - s.card).choose (2 - s.card) := by
  unfold pairSets
  rw [Finset.card_filter_powersetCard_subset s Finset.univ 2 (Finset.subset_univ _) hs,
    Finset.card_univ, Fintype.card_fin]

private theorem sum_groupIncidence_column (R : Type*) [CommRing R] (I : GroupPair) :
    (∑ g : Fin 7, groupIncidence R g I) = 2 := by
  simp only [groupIncidence, Matrix.of_apply, Finset.sum_boole]
  rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ I.val), card_groupPair I]
  norm_num

private theorem sum_groupIncidence_row (R : Type*) [CommRing R] (g : Fin 7) :
    (∑ I : GroupPair, groupIncidence R g I) = 6 := by
  change (∑ I : GroupPair, if g ∈ I.val then (1 : R) else 0) = 6
  rw [Finset.sum_coe_sort pairSets (fun I => if g ∈ I then (1 : R) else 0), Finset.sum_boole]
  have h := card_pairs_containing ({g} : Finset (Fin 7)) (by simp)
  rw [Finset.card_singleton] at h
  simp only [Finset.singleton_subset_iff] at h
  rw [h]
  norm_num [Nat.choose_one_right]

private theorem groupIncidence_mul_transpose (R : Type*) [CommRing R] :
    groupIncidence R * (groupIncidence R)ᵀ =
      (5 : R) • 1 + allOnes R (Fin 7) (Fin 7) := by
  ext g h
  let s : Finset (Fin 7) := {g, h}
  have hSum : (groupIncidence R * (groupIncidence R)ᵀ) g h =
      ∑ I : GroupPair, if s ⊆ I.val then (1 : R) else 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    by_cases hg : g ∈ I.val <;> by_cases hh : h ∈ I.val <;>
      simp [groupIncidence, s, Finset.insert_subset_iff, hg, hh]
  have hs : s.card ≤ 2 := (Finset.card_insert_le g {h}).trans_eq (by simp)
  rw [hSum, Finset.sum_coe_sort pairSets (fun I => if s ⊆ I then (1 : R) else 0), Finset.sum_boole,
    card_pairs_containing s hs]
  by_cases he : g = h
  · subst h
    have hCard : s.card = 1 := by simp [s]
    norm_num [hCard, Nat.choose_one_right, allOnes, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  · have hCard : s.card = 2 := Finset.card_pair he
    norm_num [hCard, allOnes, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, he]

private theorem groupIncidence_transpose_mul (R : Type*) [CommRing R] (I J : GroupPair) :
    ((groupIncidence R)ᵀ * groupIncidence R) I J = ((I.val ∩ J.val).card : R) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ g : Fin 7, if g ∈ I.val ∩ J.val then (1 : R) else 0 := by
      refine Finset.sum_congr rfl (fun g _ => ?_)
      by_cases hi : g ∈ I.val <;> by_cases hj : g ∈ J.val <;> simp [groupIncidence, hi, hj]
    _ = _ := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ (I.val ∩ J.val))]

private theorem pairShift_apply (R : Type*) [CommRing R] (I J : GroupPair) :
    pairShift R I J = if I = J then 6 else if Disjoint I.val J.val then 1 else 0 := by
  simp only [pairShift, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, allOnes, Matrix.of_apply, groupIncidence_transpose_mul]
  by_cases he : I = J
  · subst J
    norm_num [card_groupPair I]
  · by_cases hd : Disjoint I.val J.val
    · have hInter := Finset.disjoint_iff_inter_eq_empty.mp hd
      simp [he, hd, hInter]
    · have hPos : 0 < (I.val ∩ J.val).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun hz => hd (Finset.disjoint_iff_inter_eq_empty.mpr hz)))
      have hLe : (I.val ∩ J.val).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_groupPair I)
      have hNotTwo : (I.val ∩ J.val).card ≠ 2 := by
        intro h
        have hI : I.val ∩ J.val = I.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, card_groupPair I])
        have hJ : I.val ∩ J.val = J.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, card_groupPair J])
        exact he (Subtype.ext (hI.symm.trans hJ))
      have hOne : (I.val ∩ J.val).card = 1 := by omega
      simp [he, hd, hOne]

private theorem groupIncidence_mul_pairShift (R : Type*) [CommRing R] :
    groupIncidence R * pairShift R = (2 : R) • groupIncidence R + (4 : R) • allOnes R (Fin 7) GroupPair := by
  let W := groupIncidence R
  have hLeft : W * allOnes R GroupPair GroupPair = (6 : R) • allOnes R (Fin 7) GroupPair := by
    ext g I
    simpa [allOnes, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, W] using sum_groupIncidence_row R g
  have hRight : allOnes R (Fin 7) (Fin 7) * W = (2 : R) • allOnes R (Fin 7) GroupPair := by
    ext g I
    simpa [allOnes, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, W] using sum_groupIncidence_column R I
  change W * ((7 : R) • 1 + allOnes R GroupPair GroupPair - Wᵀ * W) = _
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hLeft, ← Matrix.mul_assoc,
    show W * Wᵀ = _ from groupIncidence_mul_transpose R, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, hRight]
  change (7 : R) • W + (6 : R) • allOnes R (Fin 7) GroupPair -
      ((5 : R) • W + (2 : R) • allOnes R (Fin 7) GroupPair) = _
  module

private theorem pairShift_mulVec_injective_rat : Function.Injective (pairShift ℚ).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro y hy
  let W := groupIncidence ℚ
  let u := W *ᵥ y
  let s := ∑ I, y I
  have hSum : (∑ g : Fin 7, u g) = 2 * s := by
    change (∑ g : Fin 7, ∑ I : GroupPair, W g I * y I) = _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, show ∀ g : GroupPair, (∑ i : Fin 7, W i g) = 2 from
      sum_groupIncidence_column ℚ, ← Finset.mul_sum]
    rfl
  have hZero : (groupIncidence ℚ * pairShift ℚ) *ᵥ y = 0 := by
    rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  rw [groupIncidence_mul_pairShift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hZero
  have hEq (g : Fin 7) : 2 * u g + 4 * s = 0 := by
    have h := congrFun hZero g
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, allOnes,
      Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, W, u, s] using h
  have hTotal : (∑ g : Fin 7, (2 * u g + 4 * s)) = 0 :=
    Finset.sum_eq_zero (fun g _ => hEq g)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum] at hTotal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hTotal
  have hS : s = 0 := by linarith
  have hU : W *ᵥ y = 0 := by
    funext g
    change u g = 0
    linarith [hEq g]
  rw [pairShift, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, show groupIncidence ℚ *ᵥ y = 0 from hU, Matrix.mulVec_zero, sub_zero] at hy
  have hY (I : GroupPair) : 7 * y I = 0 := by
    have h := congrFun hy I
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, allOnes, Matrix.mulVec,
      dotProduct, Matrix.of_apply, one_mul, show (∑ i, y i) = 0 from hS, add_zero] using h
  funext I
  change y I = (0 : ℚ)
  linarith [hY I]

private theorem pairShift_factor_mod :
    pairShift K = ((4 : K) • allOnes K GroupPair (Fin 7) - (groupIncidence K)ᵀ) * groupIncidence K := by
  have hJ : allOnes K GroupPair GroupPair =
      ((4 : K) • allOnes K GroupPair (Fin 7)) * groupIncidence K := by
    ext I J
    rw [Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, allOnes, Matrix.of_apply, one_mul,
      sum_groupIncidence_column]
    decide
  rw [pairShift, show (7 : K) = 0 by decide, zero_smul, zero_add, hJ, Matrix.sub_mul]

private abbrev F2 := ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem neg_binary_matrix {m n : Type*} (A : Matrix m n F2) : -A = A := by
  rw [← neg_one_smul F2, show (-1 : F2) = 1 by decide, one_smul]

private theorem allOnes_rank_binary (I : Type*) [Fintype I] [Nonempty I] :
    (allOnes F2 I I).rank = 1 := by
  classical
  let c : I → F2 := fun _ => 1
  have hCols : Set.range (allOnes F2 I I).col = ({c} : Set (I → F2)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_singleton c
    · intro h
      have he : x = c := Set.mem_singleton_iff.mp h
      exact ⟨Classical.choice inferInstance, he.symm⟩
  have hc : c ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.choice inferInstance))
  rw [Matrix.rank_eq_finrank_span_cols, hCols, finrank_span_singleton hc]

private theorem allOnes_mul_self_binary (I : Type*) [Fintype I] (hI : (Fintype.card I : F2) = 1) :
    allOnes F2 I I * allOnes F2 I I = allOnes F2 I I := by
  ext i j
  simpa only [Matrix.mul_apply, allOnes, Matrix.of_apply, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using hI

private theorem pairShift_rank_binary : (pairShift F2).rank = 14 := by
  let W := groupIncidence F2
  let J₇ := allOnes F2 (Fin 7) (Fin 7)
  let J₂₁ := allOnes F2 GroupPair GroupPair
  let H := Wᵀ * W
  have hJW : J₇ * W = 0 := by
    ext g I
    simp only [Matrix.mul_apply, J₇, allOnes, Matrix.of_apply, one_mul, W,
      sum_groupIncidence_column, Matrix.zero_apply]
    decide
  have hWJ : W * J₂₁ = 0 := by
    ext g I
    simp only [Matrix.mul_apply, J₂₁, allOnes, Matrix.of_apply, mul_one, W,
      sum_groupIncidence_row, Matrix.zero_apply]
    decide
  have hWW : W * Wᵀ = 1 - J₇ := by
    change groupIncidence F2 * (groupIncidence F2)ᵀ = _
    rw [groupIncidence_mul_transpose, show (5 : F2) = 1 by decide, one_smul,
      sub_eq_add_neg, neg_binary_matrix]
  have hWH : W * H = W := by
    change W * (Wᵀ * W) = W
    rw [← Matrix.mul_assoc, hWW, Matrix.sub_mul, Matrix.one_mul, hJW, sub_zero]
  have hH : H * H = H := by
    change (Wᵀ * W) * H = H
    rw [Matrix.mul_assoc, hWH]
  have hHJ : H * J₂₁ = 0 := by
    change (Wᵀ * W) * J₂₁ = 0
    rw [Matrix.mul_assoc, hWJ, Matrix.mul_zero]
  have hHT : Hᵀ = H := by
    change (Wᵀ * W)ᵀ = Wᵀ * W
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hJH : J₂₁ * H = 0 := by
    have h := congrArg Matrix.transpose hHJ
    simpa only [Matrix.transpose_mul, hHT, show J₂₁ᵀ = J₂₁ from rfl, Matrix.transpose_zero] using h
  have hJ7 : J₇ * J₇ = J₇ := allOnes_mul_self_binary _ (by rw [Fintype.card_fin]; decide)
  have hJ7Rank : J₇.rank = 1 := allOnes_rank_binary (Fin 7)
  have hRankWW : (W * Wᵀ).rank = 6 := by
    have h := FloodAsymmetryRankReduction.rank_add_rank_complement J₇ hJ7
    rw [hJ7Rank, Fintype.card_fin, ← hWW] at h
    omega
  have hRankW : W.rank = 6 := by
    have hUp := Matrix.rank_add_rank_le_card_of_mul_eq_zero hJW
    rw [hJ7Rank, Fintype.card_fin] at hUp
    have hLow := Matrix.rank_mul_le_left W Wᵀ
    omega
  have hRankH : H.rank = 6 := by
    have hUp := Matrix.rank_mul_le_right Wᵀ W
    change H.rank ≤ W.rank at hUp
    have hLow := Matrix.rank_mul_le_right W H
    rw [hWH] at hLow
    omega
  have hJ21 : J₂₁ * J₂₁ = J₂₁ := allOnes_mul_self_binary _ (by rw [card_groupPairs]; decide)
  letI : Nonempty GroupPair := Fintype.card_pos_iff.mp (by rw [card_groupPairs]; decide)
  have hRankJ21 : J₂₁.rank = 1 := allOnes_rank_binary GroupPair
  have hSum : (J₂₁ + H) * (J₂₁ + H) = J₂₁ + H := by
    simp only [Matrix.mul_add, Matrix.add_mul, hJ21, hJH, hHJ, hH, add_zero, zero_add]
  have hRankSum := FloodAsymmetryBinaryProjection.rank_add_of_orthogonal_idempotents J₂₁ H hJ21 hH hJH hHJ
  rw [hRankJ21, hRankH] at hRankSum
  have hComplement := FloodAsymmetryRankReduction.rank_add_rank_complement (J₂₁ + H) hSum
  have hC : pairShift F2 = 1 - (J₂₁ + H) := by
    change (7 : F2) • 1 + J₂₁ - H = 1 - (J₂₁ + H)
    rw [show (7 : F2) = 1 by decide, one_smul, sub_add_eq_sub_sub,
      show (1 : Matrix GroupPair GroupPair F2) - J₂₁ = 1 + J₂₁ by rw [sub_eq_add_neg, neg_binary_matrix]]
  rw [hRankSum, card_groupPairs, ← hC] at hComplement
  omega

private theorem finrank_add_le_of_disjoint_le {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {S T W : Submodule F U}
    (hS : S ≤ W) (hT : T ≤ W) (hDis : Disjoint S T) :
    finrank F S + finrank F T ≤ finrank F W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hDis.eq_bot, finrank_bot, add_zero] at h
  rw [← h]
  exact Submodule.finrank_mono (sup_le hS hT)

private theorem rank_add_le {F m n : Type*} [Field F] [Fintype m] [Fintype n] (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  let f := A.mulVecLin
  let g := B.mulVecLin
  have hAdd : (A + B).mulVecLin = f + g :=
    LinearMap.ext (fun x => Matrix.add_mulVec A B x)
  have hRange : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g :=
    LinearMap.range_add_le f g
  calc
    _ = finrank F (LinearMap.range (f + g)) := by rw [Matrix.rank, hAdd]
    _ ≤ finrank F (LinearMap.range f ⊔ LinearMap.range g : Submodule F (m → F)) :=
      Submodule.finrank_mono hRange
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range f) (LinearMap.range g)

section Exterior

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private def blockIndex (x : Outer G z) : GroupPair :=
  ⟨labelGroups G z hG x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_labelGroups G z hG x⟩⟩

private theorem blockIndex_eq_iff_mem (x : Outer G z) (I : GroupPair) :
    blockIndex G z hG x = I ↔ x ∈ block G z hG I.val := by
  rw [Subtype.ext_iff, mem_block]
  rfl

private def blockIncidence (R : Type*) [CommRing R] : Matrix (Outer G z) GroupPair R :=
  Matrix.of (fun x I => if blockIndex G z hG x = I then 1 else 0)

private def exteriorAdj (R : Type*) [CommRing R] : Matrix (Outer G z) (Outer G z) R :=
  (G.adjMatrix R).submatrix Subtype.val Subtype.val

private def exteriorPlusFour (R : Type*) [CommRing R] : Matrix (Outer G z) (Outer G z) R :=
  exteriorAdj G z R + (4 : R) • 1

private theorem exteriorPlusFour_transpose (R : Type*) [CommRing R] :
    (exteriorPlusFour G z R)ᵀ = exteriorPlusFour G z R := by
  simp [exteriorPlusFour, exteriorAdj, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_submatrix, G.transpose_adjMatrix]

private theorem blockIncidence_transpose_mul (R : Type*) [CommRing R] :
    (blockIncidence G z hG R)ᵀ * blockIncidence G z hG R = (4 : R) • 1 := by
  ext I J
  rw [Matrix.mul_apply]
  by_cases h : I = J
  · subst J
    calc
      _ = ∑ x : Outer G z, if x ∈ block G z hG I.val then (1 : R) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [Matrix.transpose_apply, blockIncidence, Matrix.of_apply, blockIndex_eq_iff_mem, mem_block]
        by_cases hx : labelGroups G z hG x = I.val <;> simp [hx]
      _ = _ := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ _),
          card_block G z hG (card_groupPair I)]
        norm_num [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  · have hZero : (∑ x : Outer G z, (blockIncidence G z hG R)ᵀ I x * blockIncidence G z hG R x J) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hx : blockIndex G z hG x = I
      · have hy : blockIndex G z hG x ≠ J := fun he => h (hx.symm.trans he)
        simp [blockIncidence, hy]
      · simp [blockIncidence, hx]
    rw [hZero]
    simp [Matrix.smul_apply, smul_eq_mul, h]

private theorem card_adj_in_same_block (hM : FollowsFanPairs G z hG) (x : Outer G z) :
    ((block G z hG (labelGroups G z hG x)).filter (fun y => G.Adj x.val y.val)).card = 2 := by
  let X := block G z hG (labelGroups G z hG x)
  have hx : x ∈ X := (mem_block G z hG _ x).mpr rfl
  obtain ⟨e, hAdj⟩ := block_induces_square G z hG hM (card_labelGroups G z hG x)
  obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
  have hp' : (e p).val = x := congrArg Subtype.val hp
  let a := e (!p.1, p.2)
  let b := e (p.1, !p.2)
  have hNe : a.val ≠ b.val := fun he =>
    Bool.not_ne_self p.1 (congrArg Prod.fst (e.injective (Subtype.ext he)))
  have flip_eq {u v : Bool} (h : u ≠ v) : (!u) = v := by
    cases u <;> cases v <;> simp_all
  have hSet : X.filter (fun y => G.Adj x.val y.val) = {a.val, b.val} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hxy⟩
      obtain ⟨q, hq⟩ := e.surjective ⟨y, hy⟩
      have hq' : (e q).val = y := congrArg Subtype.val hq
      rw [← hp', ← hq'] at hxy
      rcases (hAdj p q).mp hxy with he | he
      · right
        have hq'' : q = (p.1, !p.2) := Prod.ext he.1.symm (flip_eq he.2).symm
        rw [← hq', hq'']
      · left
        have hq'' : q = (!p.1, p.2) := Prod.ext (flip_eq he.1).symm he.2.symm
        rw [← hq', hq'']
    · rintro (rfl | rfl)
      · refine ⟨a.property, ?_⟩
        have he : G.Adj (e p).val.val a.val.val :=
          (hAdj p (!p.1, p.2)).mpr (Or.inr ⟨(Bool.not_ne_self p.1).symm, rfl⟩)
        exact Eq.mp (congrArg (fun v : Outer G z => G.Adj v.val a.val.val) hp') he
      · refine ⟨b.property, ?_⟩
        have he : G.Adj (e p).val.val b.val.val :=
          (hAdj p (p.1, !p.2)).mpr (Or.inl ⟨rfl, (Bool.not_ne_self p.2).symm⟩)
        exact Eq.mp (congrArg (fun v : Outer G z => G.Adj v.val b.val.val) hp') he
  change (X.filter (fun y => G.Adj x.val y.val)).card = 2
  rw [hSet, Finset.card_pair hNe]

private theorem card_adj_in_block (hM : FollowsFanPairs G z hG) (x : Outer G z) (I : GroupPair) :
    ((block G z hG I.val).filter (fun y => G.Adj x.val y.val)).card =
      if blockIndex G z hG x = I then 2 else if Disjoint (blockIndex G z hG x).val I.val then 1 else 0 := by
  by_cases hEq : blockIndex G z hG x = I
  · subst I
    exact (card_adj_in_same_block G z hG hM x).trans (if_pos rfl).symm
  · rw [if_neg hEq]
    by_cases hd : Disjoint (blockIndex G z hG x).val I.val
    · rw [if_pos hd]
      obtain ⟨y, hy, hUnique⟩ := existsUnique_adj_in_block G z hG hM (card_groupPair I) x hd
      have hSet : (block G z hG I.val).filter (fun v => G.Adj x.val v.val) = {y} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr hy, fun v hv => hUnique v (Finset.mem_filter.mp hv)⟩
      rw [hSet, Finset.card_singleton]
    · rw [if_neg hd, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyI, hAdj⟩ := Finset.mem_filter.mp hy
      have hLabel : labelGroups G z hG y = I.val := (mem_block G z hG I.val y).mp hyI
      have he := adj_eq_or_disjoint_groups G z hG hM hAdj
      rw [hLabel] at he
      exact he.elim (fun h => hEq (Subtype.ext h)) hd

private theorem exteriorAdj_mul_blockIncidence_apply (R : Type*) [CommRing R]
    (x : Outer G z) (I : GroupPair) :
    (exteriorAdj G z R * blockIncidence G z hG R) x I =
      (((block G z hG I.val).filter (fun y => G.Adj x.val y.val)).card : R) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y : Outer G z, if y ∈ block G z hG I.val ∧ G.Adj x.val y.val then (1 : R) else 0 := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [exteriorAdj, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, blockIncidence,
        Matrix.of_apply, blockIndex_eq_iff_mem, mem_block]
      by_cases hY : labelGroups G z hG y = I.val <;> by_cases hAdj : G.Adj x.val y.val <;> simp [hY, hAdj]
    _ = _ := by
      have hFilter :
          (Finset.univ : Finset (Outer G z)).filter (fun y => y ∈ block G z hG I.val ∧ G.Adj x.val y.val) =
            (block G z hG I.val).filter (fun y => G.Adj x.val y.val) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_boole, hFilter]

private theorem exteriorPlusFour_mul_blockIncidence (hM : FollowsFanPairs G z hG)
    (R : Type*) [CommRing R] :
    exteriorPlusFour G z R * blockIncidence G z hG R = blockIncidence G z hG R * pairShift R := by
  ext x I
  have hRow : (blockIncidence G z hG R * pairShift R) x I = pairShift R (blockIndex G z hG x) I := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (blockIndex G z hG x) (Finset.mem_univ _)]
    · simp [blockIncidence]
    · intro J _ hne
      simp [blockIncidence, Ne.symm hne]
  rw [hRow, pairShift_apply, exteriorPlusFour, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exteriorAdj_mul_blockIncidence_apply,
    card_adj_in_block G z hG hM]
  by_cases hEq : blockIndex G z hG x = I
  · norm_num [blockIncidence, hEq]
  · by_cases hd : Disjoint (blockIndex G z hG x).val I.val <;>
      simp [blockIncidence, hEq, hd]

include hG in
private theorem globalPlusFour_rank_rat_le :
    (G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)).rank ≤ 55 := by
  let A := G.adjMatrix ℚ
  let J := allOnes ℚ V V
  have hAdj : A * A + A = (12 : ℚ) • 1 + (2 : ℚ) • J :=
    adjacency_equation G ℚ hG
  have hSq := (eq_sub_iff_add_eq).mpr hAdj
  have hAJ : A * J = (14 : ℚ) • J := by
    ext i j
    have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℚ) (a := 1)
      hG.regular (v := i)
    simpa [A, J, allOnes, Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct] using h
  have hZero : (A + (4 : ℚ) • 1) * scaledGram G ℚ = 0 := by
    change (A + (4 : ℚ) • 1) * ((27 : ℚ) • 1 - (9 : ℚ) • A + J) = 0
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one]
    rw [hSq, hAJ]
    module
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hZero
  rw [scaledGram_rank_rat G hG, hG.card] at h
  change (A + (4 : ℚ) • 1).rank ≤ 55
  omega

include hG in
private theorem exteriorPlusFour_rank_rat_le : (exteriorPlusFour G z ℚ).rank ≤ 54 := by
  let A := G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)
  let C : Matrix V (Outer G z) ℚ := A.submatrix id Subtype.val
  let U := LinearMap.range C.mulVecLin
  let L := Submodule.span ℚ ({A.col z} : Set (V → ℚ))
  have hU : U ≤ LinearMap.range A.mulVecLin := by
    change LinearMap.range C.mulVecLin ≤ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  have hL : L ≤ LinearMap.range A.mulVecLin := by
    apply Submodule.span_le.mpr
    intro u hu
    have hEq : u = A.col z := Set.mem_singleton_iff.mp hu
    subst u
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨z, rfl⟩
  have hZ : A.col z z = 4 := by
    simp [A, Matrix.col, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hNonzero : A.col z ≠ 0 := by
    intro he
    have h := congrFun he z
    rw [hZ] at h
    norm_num at h
  have hC (u : V → ℚ) (hu : u ∈ U) : u z = 0 := by
    obtain ⟨v, rfl⟩ := hu
    change (∑ y : Outer G z, C z y * v y) = 0
    refine Finset.sum_eq_zero (fun y _ => ?_)
    obtain ⟨hNe, hAdj⟩ := (mem_exterior G).mp y.property
    simp [A, C, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, hNe, hAdj]
  have hDis : Disjoint L U := by
    apply Submodule.disjoint_def.mpr
    intro u hu hCu
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
    have h : a * (4 : ℚ) = 0 := by
      simpa only [Pi.smul_apply, smul_eq_mul, hZ, hC u hCu] using congrFun ha z
    have ha0 := (mul_eq_zero.mp h).resolve_right (by norm_num)
    rw [ha0, zero_smul] at ha
    exact ha.symm
  have hRank := finrank_add_le_of_disjoint_le hL hU hDis
  have hDim : finrank ℚ L = 1 := finrank_span_singleton hNonzero
  change finrank ℚ L + C.rank ≤ A.rank at hRank
  rw [hDim] at hRank
  have hRestrict : C.submatrix (Subtype.val : Outer G z → V) (id : Outer G z → Outer G z) =
      exteriorPlusFour G z ℚ := by
    ext x y
    by_cases he : x = y
    · subst y
      simp [A, C, exteriorPlusFour, exteriorAdj, Matrix.smul_apply]
    · have hNe : x.val ≠ y.val := fun h => he (Subtype.ext h)
      simp [A, C, exteriorPlusFour, exteriorAdj, Matrix.smul_apply, he, hNe]
  have hSub := Matrix.rank_submatrix_le C (Subtype.val : Outer G z → V) (id : Outer G z → Outer G z)
  rw [hRestrict] at hSub
  have hGlobal : A.rank ≤ 55 := globalPlusFour_rank_rat_le G hG
  omega

private def blockComplement (R : Type*) [CommRing R] : Matrix (Outer G z) (Outer G z) R :=
  (4 : R) • 1 - blockIncidence G z hG R * (blockIncidence G z hG R)ᵀ

private def shiftedBlockComplement (R : Type*) [CommRing R] : Matrix (Outer G z) (Outer G z) R :=
  exteriorPlusFour G z R * blockComplement G z hG R

private theorem blockComplement_mul_blockIncidence (R : Type*) [CommRing R] :
    blockComplement G z hG R * blockIncidence G z hG R = 0 := by
  rw [blockComplement, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, blockIncidence_transpose_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

private theorem shiftedBlockComplement_transpose (hM : FollowsFanPairs G z hG)
    (R : Type*) [CommRing R] :
    (shiftedBlockComplement G z hG R)ᵀ = shiftedBlockComplement G z hG R := by
  let A := exteriorPlusFour G z R
  let B := blockIncidence G z hG R
  have hPart : (A * (B * Bᵀ))ᵀ = A * (B * Bᵀ) := by
    rw [← Matrix.mul_assoc, show A * B = B * pairShift R from exteriorPlusFour_mul_blockIncidence G z hG hM R,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, pairShift_transpose,
      Matrix.mul_assoc]
  have hA : Aᵀ = A := exteriorPlusFour_transpose G z R
  change (A * ((4 : R) • 1 - B * Bᵀ))ᵀ = A * ((4 : R) • 1 - B * Bᵀ)
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_sub,
    Matrix.transpose_smul, hA, hPart]

private theorem blockIncidence_mulVec_injective_rat : Function.Injective (blockIncidence G z hG ℚ).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  have h : (4 : ℚ) • v = 0 := by
    calc
      _ = ((blockIncidence G z hG ℚ)ᵀ * blockIncidence G z hG ℚ) *ᵥ v := by
        rw [blockIncidence_transpose_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = _ := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem shiftedBlockComplement_rank_rat_le (hM : FollowsFanPairs G z hG) :
    (shiftedBlockComplement G z hG ℚ).rank ≤ 33 := by
  let A := exteriorPlusFour G z ℚ
  let B := blockIncidence G z hG ℚ
  let Q := blockComplement G z hG ℚ
  let U := LinearMap.range (A * B).mulVecLin
  let W := LinearMap.range (A * Q).mulVecLin
  have hEq : A * B = B * pairShift ℚ := exteriorPlusFour_mul_blockIncidence G z hG hM ℚ
  have hGram : Bᵀ * B = (4 : ℚ) • 1 := blockIncidence_transpose_mul G z hG ℚ
  have hU : finrank ℚ U = 21 := by
    change (A * B).rank = 21
    have hB : Function.Injective B.mulVecLin := blockIncidence_mulVec_injective_rat G z hG
    have hInj : Function.Injective (B.mulVecLin.comp (pairShift ℚ).mulVecLin) :=
      hB.comp pairShift_mulVec_injective_rat
    rw [hEq, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.finrank_range_of_inj hInj,
      Module.finrank_pi, card_groupPairs]
  have hNull : Bᵀ * (A * Q) = 0 := by
    have hZero : (A * Q) * B = 0 := by
      rw [Matrix.mul_assoc, show Q * B = 0 from blockComplement_mul_blockIncidence G z hG ℚ, Matrix.mul_zero]
    have h := congrArg Matrix.transpose hZero
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero,
      show (A * Q)ᵀ = A * Q from shiftedBlockComplement_transpose G z hG hM ℚ] using h
  have hDis : Disjoint U W := by
    apply Submodule.disjoint_def.mpr
    intro x hxU hxW
    obtain ⟨v, hv⟩ := hxU
    obtain ⟨w, hw⟩ := hxW
    change (A * B) *ᵥ v = x at hv
    change (A * Q) *ᵥ w = x at hw
    have hx : Bᵀ *ᵥ x = 0 := by rw [← hw, Matrix.mulVec_mulVec, hNull, Matrix.zero_mulVec]
    have h : (4 : ℚ) • (pairShift ℚ *ᵥ v) = 0 := calc
      _ = (Bᵀ * B) *ᵥ (pairShift ℚ *ᵥ v) := by rw [hGram, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Bᵀ *ᵥ x := by
        rw [← Matrix.mulVec_mulVec (pairShift ℚ *ᵥ v) Bᵀ B, Matrix.mulVec_mulVec v B (pairShift ℚ), ← hEq, hv]
      _ = _ := hx
    have h0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
    rw [← hv, hEq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hSubU : U ≤ LinearMap.range A.mulVecLin := by
    change LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin
  have hSubW : W ≤ LinearMap.range A.mulVecLin := by
    change LinearMap.range (A * Q).mulVecLin ≤ LinearMap.range A.mulVecLin
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range Q.mulVecLin A.mulVecLin
  have h := finrank_add_le_of_disjoint_le hSubU hSubW hDis
  change finrank ℚ U + (shiftedBlockComplement G z hG ℚ).rank ≤ A.rank at h
  rw [hU] at h
  have hCap : A.rank ≤ 54 := exteriorPlusFour_rank_rat_le G z hG
  omega

private theorem shiftedBlockComplement_map_int (R : Type*) [CommRing R] :
    (shiftedBlockComplement G z hG ℤ).map (Int.castRingHom R) = shiftedBlockComplement G z hG R := by
  let f := Int.castRingHom R
  have hAdj : f.mapMatrix (exteriorAdj G z ℤ) = exteriorAdj G z R := by
    ext x y
    change f (exteriorAdj G z ℤ x y) = exteriorAdj G z R x y
    by_cases h : G.Adj x.val y.val <;>
      simp [exteriorAdj, SimpleGraph.adjMatrix_apply, h]
  have hFour : f.mapMatrix ((4 : ℤ) • (1 : Matrix (Outer G z) (Outer G z) ℤ)) = (4 : R) • 1 := by
    ext x y
    change f (((4 : ℤ) • (1 : Matrix (Outer G z) (Outer G z) ℤ)) x y) =
      ((4 : R) • (1 : Matrix (Outer G z) (Outer G z) R)) x y
    by_cases h : x = y <;> norm_num [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, h, f]
  have hB : (blockIncidence G z hG ℤ).map f = blockIncidence G z hG R := by
    ext x I
    change f (blockIncidence G z hG ℤ x I) = blockIncidence G z hG R x I
    by_cases h : blockIndex G z hG x = I <;> simp [blockIncidence, h]
  have hBT : ((blockIncidence G z hG ℤ)ᵀ).map f = (blockIncidence G z hG R)ᵀ :=
    congrArg (fun M : Matrix (Outer G z) GroupPair R => Mᵀ) hB
  have hP : f.mapMatrix (blockIncidence G z hG ℤ * (blockIncidence G z hG ℤ)ᵀ) =
      blockIncidence G z hG R * (blockIncidence G z hG R)ᵀ := by
    change (blockIncidence G z hG ℤ * (blockIncidence G z hG ℤ)ᵀ).map f = _
    rw [Matrix.map_mul, hB, hBT]
  change f.mapMatrix (exteriorPlusFour G z ℤ * blockComplement G z hG ℤ) = _
  simp only [blockComplement, exteriorPlusFour, map_mul, map_add, map_sub, hAdj, hFour, hP,
    shiftedBlockComplement]

private theorem shiftedBlockComplement_rank_mod_le (hM : FollowsFanPairs G z hG) :
    (shiftedBlockComplement G z hG K).rank ≤ 33 := by
  have h := rank_mod_le_rank_rat 7 (shiftedBlockComplement G z hG ℤ)
    (shiftedBlockComplement_transpose G z hG hM ℤ)
  rw [shiftedBlockComplement_map_int G z hG K, shiftedBlockComplement_map_int G z hG ℚ] at h
  exact h.trans (shiftedBlockComplement_rank_rat_le G z hG hM)

private theorem exteriorOnBlockConstants_rank_mod_le (hM : FollowsFanPairs G z hG) :
    (exteriorPlusFour G z K * (blockIncidence G z hG K * (blockIncidence G z hG K)ᵀ)).rank ≤ 7 := by
  let A := exteriorPlusFour G z K
  let B := blockIncidence G z hG K
  let W := groupIncidence K
  let D := (4 : K) • allOnes K GroupPair (Fin 7) - Wᵀ
  have hFact : A * (B * Bᵀ) = (B * D) * (W * Bᵀ) := by
    rw [← Matrix.mul_assoc, show A * B = B * pairShift K from exteriorPlusFour_mul_blockIncidence G z hG hM K,
      show pairShift K = D * W from pairShift_factor_mod]
    simp only [Matrix.mul_assoc]
  change (A * (B * Bᵀ)).rank ≤ 7
  rw [hFact]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width (B * D)).trans_eq (Fintype.card_fin 7))

/-- A root whose fiber matchings follow the fan pairs forces Seidel rank at most 40. -/
theorem seidel_rank_le_40_of_followsFanPairs (hM : FollowsFanPairs G z hG) : (seidel G).rank ≤ 40 := by
  let A := exteriorPlusFour G z K
  let B := blockIncidence G z hG K
  have hSplit : (4 : K) • A =
      shiftedBlockComplement G z hG K + A * (B * Bᵀ) := by
    change (4 : K) • A = A * ((4 : K) • 1 - B * Bᵀ) + A * (B * Bᵀ)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
  have hRank : A.rank ≤ 40 := by
    calc
      _ = ((4 : K) • A).rank :=
        (FloodAsymmetryRankReduction.rank_smul_of_ne_zero 4 (by decide) A).symm
      _ ≤ (shiftedBlockComplement G z hG K).rank + (A * (B * Bᵀ)).rank := by
        rw [hSplit]
        exact rank_add_le _ _
      _ ≤ 40 := Nat.add_le_add (shiftedBlockComplement_rank_mod_le G z hG hM)
        (exteriorOnBlockConstants_rank_mod_le G z hG hM)
  have hShift : A = (-1 : K) • FloodAsymmetryExteriorOperator.exteriorShift G z := by
    change exteriorAdj G z K + (4 : K) • 1 = (-1 : K) • ((3 : K) • 1 - exteriorAdj G z K)
    rw [neg_one_smul, neg_sub, sub_eq_add_neg, ← neg_smul, show -(3 : K) = 4 by decide]
  rw [hShift, FloodAsymmetryRankReduction.rank_smul_of_ne_zero _ (by decide),
    FloodAsymmetryExteriorOperator.exteriorShift_rank_eq_seidel G z hG] at hRank
  exact hRank

section Binary

open FloodAsymmetryBinaryProjection (evenVectors constantsInEven reducedOperator)

/-- Reindex the binary adjacency by the root, fan and exterior. -/
private def binaryAdjacencyOnParts : Matrix (Parts G z) (Parts G z) F2 :=
  (G.adjMatrix F2).submatrix (vertexParts G z) (vertexParts G z)

private def fanGroupIncidence : Matrix (Fan G z) (Fin 7) F2 :=
  Matrix.of (fun a g => if fanGroup G z hG a = g then 1 else 0)

private def fanExteriorAdjacency : Matrix (Fan G z) (Outer G z) F2 :=
  (G.adjMatrix F2).submatrix Subtype.val Subtype.val

private def binaryPartIncidence : Matrix (Parts G z) (Fin 7 ⊕ GroupPair) F2 :=
  Matrix.of fun v p =>
    match v, p with
    | .inr (.inl a), .inl g => fanGroupIncidence G z hG a g
    | .inr (.inr x), .inr I => blockIncidence G z hG F2 x I
    | _, _ => 0

private def binaryPartQuotient : Matrix (Fin 7 ⊕ GroupPair) (Fin 7 ⊕ GroupPair) F2 :=
  Matrix.fromBlocks 1 0 (groupIncidence F2)ᵀ (pairShift F2)

private theorem binary_add_self (a : F2) : a + a = 0 := by
  rw [← two_mul, show (2 : F2) = 0 by decide, zero_mul]

private theorem sum_over_fanGroup_zero (f : Fin 7 → F2) :
    (∑ a : Fan G z, f (fanGroup G z hG a)) = 0 := by
  rw [← Equiv.sum_comp (fanCoords G hG z) (fun a => f (fanGroup G z hG a)), Fintype.sum_prod_type]
  simp only [fanGroup_coords, Fintype.sum_bool, binary_add_self, Finset.sum_const_zero]

private theorem binPartIncidence_mulVec (x : (Fin 7 ⊕ GroupPair) → F2) (v : Parts G z) :
    (binaryPartIncidence G z hG *ᵥ x) v =
      match v with
      | .inl _ => 0
      | .inr (.inl a) => x (.inl (fanGroup G z hG a))
      | .inr (.inr y) => x (.inr (blockIndex G z hG y)) := by
  rcases v with ⟨⟩ | (a | y) <;>
    simp [binaryPartIncidence, fanGroupIncidence, blockIncidence, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, ite_mul]

private theorem binPartIncidence_mulVec_injective : Function.Injective (binaryPartIncidence G z hG).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro x hx
  funext p
  rcases p with g | I
  · let a := fanCoords G hG z (g, false)
    have h := congrFun hx (Sum.inr (Sum.inl a) : Parts G z)
    rw [binPartIncidence_mulVec] at h
    change x (.inl (fanGroup G z hG a)) = (0 : F2) at h
    rw [show fanGroup G z hG a = g from fanGroup_coords G z hG g false] at h
    exact h
  · have hn : (block G z hG I.val).Nonempty := by
      rw [← Finset.card_pos, card_block G z hG (card_groupPair I)]
      decide
    obtain ⟨y, hy⟩ := hn
    have h := congrFun hx (Sum.inr (Sum.inr y) : Parts G z)
    rw [binPartIncidence_mulVec] at h
    change x (.inr (blockIndex G z hG y)) = (0 : F2) at h
    rw [(blockIndex_eq_iff_mem G z hG y I).mpr hy] at h
    exact h

private theorem binPartIncidence_transpose_mul :
    (binaryPartIncidence G z hG)ᵀ * binaryPartIncidence G z hG = 0 := by
  ext u v
  rcases u with g | I <;> rcases v with h | J
  all_goals
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, binaryPartIncidence,
      Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Matrix.zero_apply]
  · exact sum_over_fanGroup_zero G z hG (fun k => (if k = g then 1 else 0) * (if k = h then 1 else 0))
  · have h := congrFun (congrFun (blockIncidence_transpose_mul G z hG F2) I) J
    change ∑ x : Outer G z, blockIncidence G z hG F2 x I * blockIncidence G z hG F2 x J =
      ((4 : F2) • (1 : Matrix GroupPair GroupPair F2)) I J at h
    rw [show (4 : F2) = 0 by decide, zero_smul, Matrix.zero_apply] at h
    exact h

private theorem fanExteriorAdjacency_mul_blockIncidence :
    fanExteriorAdjacency G z * blockIncidence G z hG F2 = 0 := by
  ext a I
  have hSum : (fanExteriorAdjacency G z * blockIncidence G z hG F2) a I =
      ∑ x ∈ block G z hG I.val, if G.Adj a.val x.val then (1 : F2) else 0 := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ x : Outer G z, if x ∈ block G z hG I.val then (if G.Adj a.val x.val then (1 : F2) else 0) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [fanExteriorAdjacency, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
          blockIncidence, Matrix.of_apply, blockIndex_eq_iff_mem, mem_block]
        by_cases hX : labelGroups G z hG x = I.val <;> simp [hX]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
  rw [hSum, Matrix.zero_apply]
  obtain ⟨i, j, hij, hPair⟩ := Finset.card_eq_two.mp (card_groupPair I)
  rw [hPair, ← Finset.sum_coe_sort (block G z hG {i, j}),
    ← Equiv.sum_comp (blockCoords G z hG i j hij) (fun x => if G.Adj a.val x.val.val then (1 : F2) else 0)]
  obtain ⟨⟨k, b⟩, rfl⟩ := (fanCoords G hG z).surjective a
  have hAdj (p : Bool × Bool) :
      G.Adj (fanCoords G hG z (k, b)).val (blockCoords G z hG i j hij p).val.val ↔
        (k = i ∧ b = p.1) ∨ (k = j ∧ b = p.2) := by
    rw [G.adj_comm, ← mem_labelsAt, labelsAt_blockCoords]
    simp only [Finset.mem_insert, Finset.mem_singleton, (fanCoords G hG z).injective.eq_iff, Prod.mk.injEq]
  simp_rw [hAdj]
  by_cases hi : k = i
  · simp only [hi, hij, true_and, false_and, or_false]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero (fun u _ => by simp only [Fintype.sum_bool, binary_add_self])
  · by_cases hj : k = j
    · simp only [hj, Ne.symm hij, false_and, true_and, false_or]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_eq_zero (fun v _ => by simp only [Fintype.sum_bool, binary_add_self])
    · simp [hi, hj]

private theorem sum_exterior_to_fanGroup (x : Outer G z) (g : Fin 7) :
    (∑ a : Fan G z, (if G.Adj x.val a.val then (1 : F2) else 0) * fanGroupIncidence G z hG a g) =
      groupIncidence F2 g (blockIndex G z hG x) := by
  have hLabels : ((Finset.univ : Finset (Fan G z)).filter (fun a => G.Adj x.val a.val)) =
      labelsAt G z x.val := by
    ext a
    simp [mem_labelsAt]
  have hInj : Set.InjOn (fanGroup G z hG) (labelsAt G z x.val : Set (Fan G z)) := by
    apply Finset.card_image_iff.mp
    change (labelGroups G z hG x).card = (labelsAt G z x.val).card
    rw [card_labelGroups, card_labelsAt G z hG x]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hLabels]
  change (∑ a ∈ labelsAt G z x.val, if fanGroup G z hG a = g then (1 : F2) else 0) = _
  rw [← Finset.sum_image (f := fun k : Fin 7 => if k = g then (1 : F2) else 0) hInj]
  simp [labelGroups, blockIndex, groupIncidence]

set_option maxHeartbeats 600000 in
private theorem binaryPartQuotient_rank : binaryPartQuotient.rank = 21 := by
  let C := pairShift F2
  let D := binaryPartQuotient
  have hKer (x : (Fin 7 ⊕ GroupPair) → F2) :
      D *ᵥ x = 0 ↔ (∀ g, x (.inl g) = 0) ∧ C *ᵥ (x ∘ Sum.inr) = 0 := by
    have hLeft (g : Fin 7) : (D *ᵥ x) (.inl g) = x (.inl g) := by
      simp [D, binaryPartQuotient, Matrix.fromBlocks_mulVec]
    have hRight (I : GroupPair) :
        (D *ᵥ x) (.inr I) = ((groupIncidence F2)ᵀ *ᵥ (x ∘ Sum.inl)) I + (C *ᵥ (x ∘ Sum.inr)) I := by
      simp [D, binaryPartQuotient, C, Matrix.fromBlocks_mulVec]
    constructor
    · intro h
      have hF : ∀ g, x (.inl g) = 0 := fun g => (hLeft g).symm.trans (congrFun h (.inl g))
      refine ⟨hF, ?_⟩
      have hL : x ∘ Sum.inl = 0 := funext hF
      funext I
      have he := congrFun h (.inr I)
      rw [hRight, hL, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at he
      exact he
    · rintro ⟨hF, hR⟩
      have hL : x ∘ Sum.inl = 0 := funext hF
      funext p
      rcases p with g | I
      · rw [hLeft, hF g]
        rfl
      · rw [hRight, hL, Matrix.mulVec_zero, hR, Pi.zero_apply, zero_add]
        rfl
  let restriction : ((Fin 7 ⊕ GroupPair) → F2) →ₗ[F2] (GroupPair → F2) :=
    LinearMap.funLeft F2 F2 Sum.inr
  let project := restriction.comp (LinearMap.ker D.mulVecLin).subtype
  have hMaps (x : LinearMap.ker D.mulVecLin) : project x ∈ LinearMap.ker C.mulVecLin := by
    change C *ᵥ (x.val ∘ Sum.inr) = 0
    exact ((hKer x.val).mp x.property).2
  let f : LinearMap.ker D.mulVecLin →ₗ[F2] LinearMap.ker C.mulVecLin :=
    project.codRestrict _ hMaps
  have hBij : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext c
      rcases c with g | I
      · exact (((hKer x.val).mp x.property).1 g).trans (((hKer y.val).mp y.property).1 g).symm
      · exact congrArg (fun v : LinearMap.ker C.mulVecLin => v.val I) he
    · intro y
      let x := Sum.elim (0 : Fin 7 → F2) y.val
      have hx : x ∈ LinearMap.ker D.mulVecLin := by
        change D *ᵥ x = 0
        exact (hKer x).mpr ⟨fun _ => rfl, y.property⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hDim := (LinearEquiv.ofBijective f hBij).finrank_eq
  have hD := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hC := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, card_groupPairs, hDim] at hD
  change C.rank + finrank F2 (LinearMap.ker C.mulVecLin) = _ at hC
  rw [show C.rank = 14 from pairShift_rank_binary, Module.finrank_pi, card_groupPairs] at hC
  change D.rank = 21
  omega

private theorem binaryAdjacency_mul_partIncidence (hM : FollowsFanPairs G z hG) :
    binaryAdjacencyOnParts G z * binaryPartIncidence G z hG =
      binaryPartIncidence G z hG * binaryPartQuotient := by
  have hL (v : Parts G z) (p : Fin 7 ⊕ GroupPair) :
      (binaryAdjacencyOnParts G z * binaryPartIncidence G z hG) v p =
        match p with
        | .inl g => ∑ a : Fan G z, (if G.Adj (vertexParts G z v) a.val then (1 : F2) else 0) *
            fanGroupIncidence G z hG a g
        | .inr I => ∑ x : Outer G z, (if G.Adj (vertexParts G z v) x.val then (1 : F2) else 0) *
            blockIncidence G z hG F2 x I := by
    cases p <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, binaryAdjacencyOnParts, binaryPartIncidence,
        Matrix.submatrix_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, vertexParts_fan,
        vertexParts_outer, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    all_goals
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : G.Adj (vertexParts G z v) y.val <;> simp [h]
  have hR (v : Parts G z) (p : Fin 7 ⊕ GroupPair) :
      (binaryPartIncidence G z hG * binaryPartQuotient) v p =
        match v with
        | .inl _ => 0
        | .inr (.inl a) => binaryPartQuotient (.inl (fanGroup G z hG a)) p
        | .inr (.inr x) => binaryPartQuotient (.inr (blockIndex G z hG x)) p :=
    binPartIncidence_mulVec G z hG (binaryPartQuotient.col p) v
  have hExterior : exteriorAdj G z F2 * blockIncidence G z hG F2 =
      blockIncidence G z hG F2 * pairShift F2 := by
    have h := exteriorPlusFour_mul_blockIncidence G z hG hM F2
    simpa only [exteriorPlusFour, show (4 : F2) = 0 by decide, zero_smul, add_zero] using h
  ext v p
  rw [hL, hR]
  rcases v with ⟨⟩ | (a | x) <;> rcases p with g | I
  · change (∑ a : Fan G z, (if G.Adj z a.val then (1 : F2) else 0) * fanGroupIncidence G z hG a g) = 0
    simp only [fan_adj, if_true, one_mul]
    exact sum_over_fanGroup_zero G z hG (fun k => if k = g then 1 else 0)
  · change (∑ x : Outer G z, (if G.Adj z x.val then (1 : F2) else 0) * blockIncidence G z hG F2 x I) = 0
    exact Finset.sum_eq_zero (fun x _ => by rw [if_neg ((mem_exterior G).mp x.property).2, zero_mul])
  · simp only [vertexParts_fan, binaryPartQuotient, Matrix.fromBlocks_apply₁₁]
    let m := (fanPairing G hG z).partner a
    simp_rw [fanPairing_adj G hG z a]
    change (∑ b : Fan G z, (if m = b then (1 : F2) else 0) * fanGroupIncidence G z hG b g) = _
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
    · simp [m, fanGroupIncidence, Matrix.one_apply]
    · intro b _ hNe
      simp [Ne.symm hNe]
  · have h := congrFun (congrFun (fanExteriorAdjacency_mul_blockIncidence G z hG) a) I
    exact h
  · exact sum_exterior_to_fanGroup G z hG x g
  · have h := congrFun (congrFun hExterior x) I
    change (exteriorAdj G z F2 * blockIncidence G z hG F2) x I =
      pairShift F2 (blockIndex G z hG x) I
    rw [h, Matrix.mul_apply, Finset.sum_eq_single_of_mem (blockIndex G z hG x) (Finset.mem_univ _)]
    · simp [blockIncidence]
    · intro J _ hNe
      simp [blockIncidence, Ne.symm hNe]

private theorem binaryAdjacencyOnParts_transpose :
    (binaryAdjacencyOnParts G z)ᵀ = binaryAdjacencyOnParts G z := by
  rw [binaryAdjacencyOnParts, transpose_submatrix, G.transpose_adjMatrix]

include hG in
private theorem binaryAdjacencyOnParts_mul_self :
    binaryAdjacencyOnParts G z * binaryAdjacencyOnParts G z = binaryAdjacencyOnParts G z := by
  unfold binaryAdjacencyOnParts
  rw [Matrix.submatrix_mul_equiv (G.adjMatrix F2) (G.adjMatrix F2) (vertexParts G z)
    (vertexParts G z) (vertexParts G z), FloodAsymmetryRankReduction.adjMatrix_mul_self_mod_two G hG]

include hG in
private theorem binaryAdjacencyOnParts_rank : (binaryAdjacencyOnParts G z).rank = 54 := by
  rw [binaryAdjacencyOnParts, Matrix.rank_submatrix (G.adjMatrix F2) (vertexParts G z) (vertexParts G z),
    FloodAsymmetryRankReduction.adjMatrix_rank_mod_two G hG]

private theorem binaryAdjacency_mul_partIncidence_rank (hM : FollowsFanPairs G z hG) :
    (binaryAdjacencyOnParts G z * binaryPartIncidence G z hG).rank = 21 := by
  let T := binaryPartIncidence G z hG
  have hT : Function.Injective T.mulVecLin := binPartIncidence_mulVec_injective G z hG
  calc
    _ = (T * binaryPartQuotient).rank := by rw [binaryAdjacency_mul_partIncidence G z hG hM]
    _ = binaryPartQuotient.rank := by
      rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective T.mulVecLin hT _).finrank_eq.symm
    _ = 21 := binaryPartQuotient_rank

/-- Binary vectors summing to zero on each fan pair and exterior square,
modulo the separate constants on those parts. -/
abbrev FiberBinaryQuotient :=
  evenVectors (binaryPartIncidence G z hG) ⧸ constantsInEven (binaryPartIncidence G z hG)

/-- The adjacency projection on the binary quotient of the rooted partition. -/
def fiberBinaryOperator (hM : FollowsFanPairs G z hG) : Module.End F2 (FiberBinaryQuotient G z hG) :=
  reducedOperator (binaryAdjacencyOnParts G z) (binaryPartIncidence G z hG) binaryPartQuotient
    (binaryAdjacencyOnParts_transpose G z) (binaryAdjacency_mul_partIncidence G z hG hM)

/-- The quotient of the rooted partition has ambient dimension 43. -/
theorem finrank_fiberBinaryQuotient : finrank F2 (FiberBinaryQuotient G z hG) = 43 := by
  let T := binaryPartIncidence G z hG
  have hT : T.rank = 28 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (binPartIncidence_mulVec_injective G z hG),
      Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, card_groupPairs]
  have hP : LinearMap.range T.mulVecLin ≤ evenVectors T := by
    change LinearMap.range T.mulVecLin ≤ LinearMap.ker Tᵀ.mulVecLin
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul,
      show Tᵀ * T = 0 from binPartIncidence_transpose_mul G z hG, Matrix.mulVecLin_zero]
  have hE := LinearMap.finrank_range_add_finrank_ker Tᵀ.mulVecLin
  have hParts : Fintype.card (Parts G z) = 99 := (Fintype.card_congr (vertexParts G z)).trans hG.card
  rw [← Matrix.rank, Matrix.rank_transpose, hT, Module.finrank_pi, hParts] at hE
  have hConstants : finrank F2 (constantsInEven T) = 28 := by
    change finrank F2 ((LinearMap.range T.mulVecLin).comap (evenVectors T).subtype) = 28
    rw [(Submodule.comapSubtypeEquivOfLe hP).finrank_eq, ← Matrix.rank, hT]
  have hQuot := Submodule.finrank_quotient_add_finrank (constantsInEven T)
  rw [hConstants] at hQuot
  change 28 + finrank F2 (evenVectors T) = 99 at hE
  change finrank F2 (evenVectors T ⧸ constantsInEven T) = 43
  omega

theorem fiberBinaryOperator_idempotent (hM : FollowsFanPairs G z hG) :
    fiberBinaryOperator G z hG hM * fiberBinaryOperator G z hG hM = fiberBinaryOperator G z hG hM :=
  FloodAsymmetryBinaryProjection.reducedOperator_idempotent (binaryAdjacencyOnParts G z)
    (binaryPartIncidence G z hG) binaryPartQuotient (binaryAdjacencyOnParts_transpose G z)
    (binaryAdjacency_mul_partIncidence G z hG hM) (binaryAdjacencyOnParts_mul_self G z hG)

/-- The binary projection on the rooted quotient has rank 12. -/
theorem fiberBinaryOperator_rank (hM : FollowsFanPairs G z hG) :
    finrank F2 (LinearMap.range (fiberBinaryOperator G z hG hM)) = 12 := by
  have h := FloodAsymmetryBinaryProjection.finrank_range_reducedOperator_add_twice (binaryAdjacencyOnParts G z)
    (binaryPartIncidence G z hG) binaryPartQuotient (binaryAdjacencyOnParts_transpose G z)
    (binaryAdjacency_mul_partIncidence G z hG hM) (binaryAdjacencyOnParts_mul_self G z hG)
    (binPartIncidence_transpose_mul G z hG)
  change finrank F2 (LinearMap.range (fiberBinaryOperator G z hG hM)) +
    2 * (binaryAdjacencyOnParts G z * binaryPartIncidence G z hG).rank = (binaryAdjacencyOnParts G z).rank at h
  rw [binaryAdjacency_mul_partIncidence_rank G z hG hM, binaryAdjacencyOnParts_rank G z hG] at h
  omega

/-- Evaluation at the root descends to the binary quotient. -/
def fiberBinaryRootCoordinate : FiberBinaryQuotient G z hG →ₗ[F2] F2 := by
  let T := binaryPartIncidence G z hG
  let f : evenVectors T →ₗ[F2] F2 :=
    (LinearMap.proj (Sum.inl () : Parts G z)).comp (evenVectors T).subtype
  refine (constantsInEven T).liftQ f ?_
  rintro x ⟨y, hy⟩
  have he : T *ᵥ y = x.val := hy
  change x.val (.inl ()) = 0
  rw [← he, binPartIncidence_mulVec]

private theorem fiberBinaryRootCoordinate_surjective : Function.Surjective (fiberBinaryRootCoordinate G z hG) := by
  intro u
  let x : Parts G z → F2 := Sum.elim (fun _ => u) (fun _ => 0)
  have hx : x ∈ evenVectors (binaryPartIncidence G z hG) := by
    change (binaryPartIncidence G z hG)ᵀ *ᵥ x = 0
    funext p
    change (∑ v : Parts G z, (binaryPartIncidence G z hG) v p * x v) = 0
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rcases v with a | (b | c) <;> cases p <;>
      simp [binaryPartIncidence, x]
  let y : evenVectors (binaryPartIncidence G z hG) := ⟨x, hx⟩
  refine ⟨(constantsInEven (binaryPartIncidence G z hG)).mkQ y, ?_⟩
  change x (.inl ()) = u
  rfl

/-- Fixing the root coordinate to zero leaves 42 dimensions. -/
theorem finrank_fiberBinaryRootKernel : finrank F2 (LinearMap.ker (fiberBinaryRootCoordinate G z hG)) = 42 := by
  have h := LinearMap.finrank_range_add_finrank_ker (fiberBinaryRootCoordinate G z hG)
  rw [LinearMap.range_eq_top.mpr (fiberBinaryRootCoordinate_surjective G z hG), finrank_top,
    Module.finrank_self, finrank_fiberBinaryQuotient G z hG] at h
  omega

private theorem sum_fanCoords_zero_in_evenVectors (x : evenVectors (binaryPartIncidence G z hG)) :
    (∑ a : Fan G z, x.val (.inr (.inl a))) = 0 := by
  have hZero : (binaryPartIncidence G z hG)ᵀ *ᵥ x.val = 0 := x.property
  have hSum :
      (∑ g : Fin 7, ((binaryPartIncidence G z hG)ᵀ *ᵥ x.val) (.inl g)) =
        ∑ a : Fan G z, x.val (.inr (.inl a)) := calc
    _ = ∑ g : Fin 7, ∑ a : Fan G z, fanGroupIncidence G z hG a g * x.val (.inr (.inl a)) := by
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, binaryPartIncidence,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    _ = ∑ a : Fan G z, ∑ g : Fin 7, fanGroupIncidence G z hG a g * x.val (.inr (.inl a)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun a _ => by simp [fanGroupIncidence, ite_mul])
  rw [hZero] at hSum
  simpa only [Pi.zero_apply, Finset.sum_const_zero] using hSum.symm

private theorem binaryAdjacency_mulVec_root (x : Parts G z → F2) :
    (binaryAdjacencyOnParts G z *ᵥ x) (.inl ()) = ∑ a : Fan G z, x (.inr (.inl a)) := by
  have hRoot (u : Unit) : vertexParts G z (.inl u) = z := rfl
  have hOuter (y : Outer G z) : ¬G.Adj z y.val := ((mem_exterior G).mp y.property).2
  simp [binaryAdjacencyOnParts, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    SimpleGraph.adjMatrix_apply, hRoot, vertexParts_fan, vertexParts_outer, fan_adj, hOuter]

/-- The image of the quotient projection has root coordinate zero. -/
theorem fiberBinaryOperator_range_le_rootKernel (hM : FollowsFanPairs G z hG) :
    LinearMap.range (fiberBinaryOperator G z hG hM) ≤ LinearMap.ker (fiberBinaryRootCoordinate G z hG) := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := (constantsInEven (binaryPartIncidence G z hG)).mkQ_surjective q
  change (binaryAdjacencyOnParts G z *ᵥ x.val) (.inl ()) = 0
  rw [binaryAdjacency_mulVec_root, sum_fanCoords_zero_in_evenVectors G z hG x]

/-- The quotient projection on the 42-dimensional space with root coordinate zero. -/
def fiberBinaryZeroRootOperator (hM : FollowsFanPairs G z hG) :
    Module.End F2 (LinearMap.ker (fiberBinaryRootCoordinate G z hG)) :=
  (fiberBinaryOperator G z hG hM).restrict (fun x _ =>
    fiberBinaryOperator_range_le_rootKernel G z hG hM ⟨x, rfl⟩)

theorem fiberBinaryZeroRootOperator_idempotent (hM : FollowsFanPairs G z hG) :
    fiberBinaryZeroRootOperator G z hG hM * fiberBinaryZeroRootOperator G z hG hM =
      fiberBinaryZeroRootOperator G z hG hM := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun a : Module.End F2 (FiberBinaryQuotient G z hG) => a x.val)
    (fiberBinaryOperator_idempotent G z hG hM)

theorem fiberBinaryZeroRootOperator_rank (hM : FollowsFanPairs G z hG) :
    finrank F2 (LinearMap.range (fiberBinaryZeroRootOperator G z hG hM)) = 12 := by
  let a := fiberBinaryOperator G z hG hM
  let Z := LinearMap.ker (fiberBinaryRootCoordinate G z hG)
  have hIn : LinearMap.range a ≤ Z := fiberBinaryOperator_range_le_rootKernel G z hG hM
  have hMap : Z.map a = LinearMap.range a := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · intro hy
      refine ⟨y, hIn hy, ?_⟩
      obtain ⟨x, rfl⟩ := hy
      exact congrArg (fun b : Module.End F2 (FiberBinaryQuotient G z hG) => b x)
        (fiberBinaryOperator_idempotent G z hG hM)
  rw [fiberBinaryZeroRootOperator, LinearMap.range_restrict]
  change finrank F2 ((Z.map a).comap Z.subtype) = 12
  rw [hMap, (Submodule.comapSubtypeEquivOfLe hIn).finrank_eq]
  exact fiberBinaryOperator_rank G z hG hM

section SquareImages

open FloodAsymmetryBinaryProjection
  (quotientDot quotientDot_comm quotientDot_nondegenerate quotientDot_reducedOperator
    quotientDot_reducedOperator_mkQ quotientDot_reducedOperator_mkQ_both
    nondegenerate_restrict_range_of_self_adjoint)

private abbrev Square (I : GroupPair) := ↥(block G z hG I.val)

private theorem card_square (I : GroupPair) : Fintype.card (Square G z hG I) = 4 := by
  rw [Fintype.card_coe, card_block G z hG (card_groupPair I)]

private theorem square_nonempty (I : GroupPair) : Nonempty (Square G z hG I) :=
  Fintype.card_pos_iff.mp (by rw [card_square]; norm_num)

private def squareSum (I : GroupPair) : (Square G z hG I → F2) →ₗ[F2] F2 :=
  ∑ u : Square G z hG I, LinearMap.proj u

private abbrev SquareEven (I : GroupPair) := LinearMap.ker (squareSum G z hG I)

private theorem squareSum_apply (I : GroupPair) (f : Square G z hG I → F2) :
    squareSum G z hG I f = ∑ u, f u := by
  simp only [squareSum, LinearMap.sum_apply, LinearMap.proj_apply]

private theorem sum_squareEven (I : GroupPair) (f : SquareEven G z hG I) : (∑ u, f.val u) = 0 := by
  rw [← squareSum_apply]
  exact f.property

private theorem finrank_squareEven (I : GroupPair) : finrank F2 (SquareEven G z hG I) = 3 := by
  obtain ⟨u⟩ := square_nonempty G z hG I
  have hSurj : Function.Surjective (squareSum G z hG I) := by
    intro a
    refine ⟨Pi.single u a, ?_⟩
    rw [squareSum_apply]
    simp [Pi.single_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (squareSum G z hG I)
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self, Module.finrank_pi, card_square] at h
  change 1 + finrank F2 (SquareEven G z hG I) = 4 at h
  omega

private def squarePlace (I : GroupPair) (u : Square G z hG I) : Parts G z :=
  Sum.inr (Sum.inr u.val)

private theorem squarePlace_injective (I : GroupPair) : Function.Injective (squarePlace G z hG I) :=
  fun _ _ h => Subtype.ext (Sum.inr.inj (Sum.inr.inj h))

private theorem square_blockIndex (I : GroupPair) (u : Square G z hG I) :
    blockIndex G z hG u.val = I :=
  (blockIndex_eq_iff_mem G z hG u.val I).mpr u.property

private def squareLift (I : GroupPair) :
    (Square G z hG I → F2) →ₗ[F2] (Parts G z → F2) :=
  ∑ u : Square G z hG I, (LinearMap.proj u).smulRight (Pi.single (squarePlace G z hG I u) (1 : F2))

private theorem squareLift_apply (I : GroupPair) (f : Square G z hG I → F2) :
    squareLift G z hG I f = ∑ u, f u • Pi.single (squarePlace G z hG I u) 1 := by
  simp only [squareLift, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem squareLift_at (I : GroupPair) (f : Square G z hG I → F2) (u : Square G z hG I) :
    squareLift G z hG I f (squarePlace G z hG I u) = f u := by
  rw [squareLift_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp
  · intro v _ hne
    have hPlace : squarePlace G z hG I u ≠ squarePlace G z hG I v :=
      fun h => hne ((squarePlace_injective G z hG I h).symm)
    simp [Pi.single_eq_of_ne hPlace]

private theorem squareLift_off (I : GroupPair) (f : Square G z hG I → F2) (v : Parts G z)
    (hv : ∀ u, v ≠ squarePlace G z hG I u) : squareLift G z hG I f v = 0 := by
  rw [squareLift_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun u _ => by simp [Pi.single_eq_of_ne (hv u)])

private theorem matrix_mul_squareLift {W : Type*} (M : Matrix W (Parts G z) F2)
    (I : GroupPair) (f : Square G z hG I → F2) (v : W) :
    (M *ᵥ squareLift G z hG I f) v = ∑ u, M v (squarePlace G z hG I u) * f u := by
  change M.mulVecLin (squareLift G z hG I f) v = _
  simp only [squareLift_apply, map_sum, map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Finset.sum_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem dotProduct_squareLift (I : GroupPair) (f : Square G z hG I → F2) (x : Parts G z → F2) :
    x ⬝ᵥ squareLift G z hG I f = ∑ u, x (squarePlace G z hG I u) * f u := by
  rw [squareLift_apply, dotProduct_sum]
  simp [dotProduct_smul, dotProduct_single, smul_eq_mul, mul_comm]

private def squareLiftEven (I : GroupPair) :
    SquareEven G z hG I →ₗ[F2] evenVectors (binaryPartIncidence G z hG) :=
  ((squareLift G z hG I).comp (SquareEven G z hG I).subtype).codRestrict _ (fun f => by
    change (binaryPartIncidence G z hG)ᵀ *ᵥ squareLift G z hG I f.val = 0
    funext p
    rw [matrix_mul_squareLift]
    rcases p with g | J
    · simp [Matrix.transpose_apply, binaryPartIncidence, squarePlace]
    · by_cases hIJ : I = J
      · subst J
        simpa [Matrix.transpose_apply, binaryPartIncidence, squarePlace, blockIncidence,
          square_blockIndex] using sum_squareEven G z hG I f
      · simp [Matrix.transpose_apply, binaryPartIncidence, squarePlace, blockIncidence,
          square_blockIndex, hIJ])

/-- The twelve-dimensional image of the binary projection. -/
abbrev FiberBinaryImage (hM : FollowsFanPairs G z hG) :=
  LinearMap.range (fiberBinaryOperator G z hG hM)

private theorem fiberBinaryOperator_self_adjoint (hM : FollowsFanPairs G z hG)
    (x y : FiberBinaryQuotient G z hG) :
    quotientDot (binaryPartIncidence G z hG) (fiberBinaryOperator G z hG hM x) y =
      quotientDot (binaryPartIncidence G z hG) x (fiberBinaryOperator G z hG hM y) :=
  quotientDot_reducedOperator _ _ _ (binaryAdjacencyOnParts_transpose G z)
    (binaryAdjacency_mul_partIncidence G z hG hM) x y

/-- The binary pairing restricted to the image of the projection. -/
def fiberBinaryImageDot (hM : FollowsFanPairs G z hG) :
    LinearMap.BilinForm F2 (FiberBinaryImage G z hG hM) :=
  (quotientDot (binaryPartIncidence G z hG)).restrict _

theorem fiberBinaryImageDot_symm (hM : FollowsFanPairs G z hG) :
    (fiberBinaryImageDot G z hG hM).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (fun x y => quotientDot_comm (binaryPartIncidence G z hG) x.val y.val)

theorem fiberBinaryImageDot_nondegenerate (hM : FollowsFanPairs G z hG) :
    (fiberBinaryImageDot G z hG hM).Nondegenerate :=
  nondegenerate_restrict_range_of_self_adjoint _ (quotientDot_nondegenerate _)
    (LinearMap.BilinForm.isSymm_def.mpr (quotientDot_comm (binaryPartIncidence G z hG)))
    (fiberBinaryOperator G z hG hM) (fiberBinaryOperator_idempotent G z hG hM)
    (fiberBinaryOperator_self_adjoint G z hG hM)

private def squareImageMap (hM : FollowsFanPairs G z hG) (I : GroupPair) :
    SquareEven G z hG I →ₗ[F2] FiberBinaryImage G z hG hM :=
  (fiberBinaryOperator G z hG hM).rangeRestrict.comp
    ((constantsInEven (binaryPartIncidence G z hG)).mkQ.comp (squareLiftEven G z hG I))

private theorem squareImageDot_apply (hM : FollowsFanPairs G z hG) (I J : GroupPair)
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) =
      ∑ y : Square G z hG J,
        (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f.val) (squarePlace G z hG J y) * g.val y := by
  let T := binaryPartIncidence G z hG
  let P := fiberBinaryOperator G z hG hM
  let u := squareLiftEven G z hG I f
  let v := squareLiftEven G z hG J g
  let x := (constantsInEven T).mkQ u
  let y := (constantsInEven T).mkQ v
  change quotientDot T (P x) (P y) = _
  have hProj : P (P x) = P x :=
    congrArg (fun p : Module.End F2 (FiberBinaryQuotient G z hG) => p x)
      (fiberBinaryOperator_idempotent G z hG hM)
  have h := fiberBinaryOperator_self_adjoint G z hG hM (P x) y
  change quotientDot T (P (P x)) y = quotientDot T (P x) (P y) at h
  rw [hProj] at h
  rw [← h]
  have hLift := quotientDot_reducedOperator_mkQ (binaryAdjacencyOnParts G z) T binaryPartQuotient
    (binaryAdjacencyOnParts_transpose G z) (binaryAdjacency_mul_partIncidence G z hG hM) u v
  change quotientDot T (P x) y =
    (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f.val) ⬝ᵥ squareLift G z hG J g.val at hLift
  rw [hLift]
  exact dotProduct_squareLift G z hG J g.val _

private theorem squareLift_const (I : GroupPair) (a : F2) :
    squareLift G z hG I (fun _ => a) = binaryPartIncidence G z hG *ᵥ Pi.single (.inr I) a := by
  funext v
  rw [binPartIncidence_mulVec]
  rcases v with root | (b | x)
  · exact squareLift_off G z hG I _ _ (fun u => by simp [squarePlace])
  · rw [squareLift_off G z hG I _ _ (fun u => by simp [squarePlace])]
    simp
  · by_cases hx : blockIndex G z hG x = I
    · let u : Square G z hG I := ⟨x, (blockIndex_eq_iff_mem G z hG x I).mp hx⟩
      change squareLift G z hG I (fun _ => a) (squarePlace G z hG I u) = _
      rw [squareLift_at]
      simp [hx]
    · have hOff (u : Square G z hG I) : (Sum.inr (Sum.inr x) : Parts G z) ≠ squarePlace G z hG I u := by
        intro he
        have hxu : x = u.val := Sum.inr.inj (Sum.inr.inj he)
        exact hx (hxu ▸ square_blockIndex G z hG I u)
      rw [squareLift_off G z hG I _ _ hOff]
      simp [Pi.single_eq_of_ne (fun h : Sum.inr (blockIndex G z hG x) =
        (Sum.inr I : Fin 7 ⊕ GroupPair) => hx (Sum.inr.inj h))]

private theorem squareImageMap_eq_zero_of_constant (hM : FollowsFanPairs G z hG) (I : GroupPair)
    (f : SquareEven G z hG I) (a : F2) (ha : ∀ u, f.val u = a) :
    squareImageMap G z hG hM I f = 0 := by
  let T := binaryPartIncidence G z hG
  let v := squareLiftEven G z hG I f
  have h := squareLift_const G z hG I a
  have hf : f.val = fun _ => a := funext ha
  have hV : v.val = T *ᵥ Pi.single (.inr I) a := by
    change squareLift G z hG I f.val = _
    rwa [hf]
  have hQ : (constantsInEven T).mkQ v = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨Pi.single (.inr I) a, hV.symm⟩
  change (fiberBinaryOperator G z hG hM).rangeRestrict ((constantsInEven T).mkQ v) = 0
  rw [hQ, map_zero]

private theorem squareLift_mul_at_match (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (hDis : Disjoint I.val J.val) (f : Square G z hG I → F2)
    (u : Square G z hG I) (y : Square G z hG J) (hAdj : G.Adj u.val.val y.val.val) :
    (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f) (squarePlace G z hG J y) = f u := by
  have hJ : labelGroups G z hG y.val = J.val := (mem_block G z hG _ _).mp y.property
  have hY : Disjoint (labelGroups G z hG y.val) I.val := by rw [hJ]; exact hDis.symm
  obtain ⟨w, _, hw⟩ := existsUnique_adj_in_block G z hG hM (card_groupPair I) y.val hY
  rw [matrix_mul_squareLift, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [binaryAdjacencyOnParts, squarePlace, vertexParts_outer, SimpleGraph.adjMatrix_apply, hAdj.symm]
  · intro t _ hNe
    have hNonedge : ¬G.Adj y.val.val t.val.val := by
      intro ht
      exact hNe (Subtype.ext ((hw t.val ⟨t.property, ht⟩).trans
        (hw u.val ⟨u.property, hAdj.symm⟩).symm))
    simp [binaryAdjacencyOnParts, squarePlace, vertexParts_outer, SimpleGraph.adjMatrix_apply, hNonedge]

private def squareProbe (I : GroupPair) (u v : Square G z hG I) : SquareEven G z hG I :=
  ⟨Pi.single u 1 + Pi.single v 1, by
    apply LinearMap.mem_ker.mpr
    rw [map_add, squareSum_apply, squareSum_apply]
    simp [Pi.single_apply, binary_add_self]⟩

private theorem dotProduct_squareProbe (I : GroupPair) (f : Square G z hG I → F2)
    (u v : Square G z hG I) : f ⬝ᵥ (squareProbe G z hG I u v).val = f u + f v := by
  change f ⬝ᵥ (Pi.single u 1 + Pi.single v 1) = _
  rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]

private theorem square_function_constant_of_dot_zero (I : GroupPair) (f : Square G z hG I → F2)
    (hDot : ∀ g : SquareEven G z hG I, f ⬝ᵥ g.val = 0) : ∃ a : F2, ∀ u, f u = a := by
  obtain ⟨v⟩ := square_nonempty G z hG I
  refine ⟨f v, fun u => ?_⟩
  have h := hDot (squareProbe G z hG I u v)
  rw [dotProduct_squareProbe] at h
  calc
    f u = (f u + f v) + f v := by rw [add_assoc, binary_add_self, add_zero]
    _ = f v := by rw [h, zero_add]

private def squareTransportFun {I J : GroupPair} (e : Square G z hG I ≃ Square G z hG J)
    (f : SquareEven G z hG I) : SquareEven G z hG J :=
  ⟨f.val ∘ e.symm, LinearMap.mem_ker.mpr (by
    rw [squareSum_apply]
    change (∑ u, f.val (e.symm u)) = 0
    rw [e.symm.sum_comp f.val, sum_squareEven G z hG I f])⟩

private def squareTransport {I J : GroupPair} (e : Square G z hG I ≃ Square G z hG J) :
    SquareEven G z hG I ≃ₗ[F2] SquareEven G z hG J where
  toFun := squareTransportFun G z hG e
  invFun := squareTransportFun G z hG e.symm
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := Subtype.ext (funext fun x => congrArg f.val (e.symm_apply_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (e.apply_symm_apply x))

private theorem squareTransport_apply {I J : GroupPair} (e : Square G z hG I ≃ Square G z hG J)
    (f : SquareEven G z hG I) (v : Square G z hG J) :
    (squareTransport G z hG e f).val v = f.val (e.symm v) := rfl

private theorem squareTransport_symm_apply_apply {I J : GroupPair} (e : Square G z hG I ≃ Square G z hG J)
    (f : SquareEven G z hG I) : squareTransport G z hG e.symm (squareTransport G z hG e f) = f :=
  (squareTransport G z hG e).symm_apply_apply f

private theorem squareTransport_apply_symm_apply {I J : GroupPair} (e : Square G z hG I ≃ Square G z hG J)
    (f : SquareEven G z hG J) : squareTransport G z hG e (squareTransport G z hG e.symm f) = f :=
  (squareTransport G z hG e).apply_symm_apply f

private abbrev squareMatching (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (hd : Disjoint I.val J.val) : Square G z hG I ≃ Square G z hG J :=
  blockMatching G z hG hM (card_groupPair I) (card_groupPair J) hd

private def squareRow (I J : GroupPair) (f : Square G z hG I → F2) (y : Square G z hG J) : F2 :=
  (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f) (squarePlace G z hG J y)

private theorem squareRow_eq_transport (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (hd : Disjoint I.val J.val) (f : SquareEven G z hG I) :
    squareRow G z hG I J f.val = (squareTransport G z hG (squareMatching G z hG hM hd) f).val := by
  let e := squareMatching G z hG hM hd
  funext y
  have ha : G.Adj (e.symm y).val.val y.val.val := by
    simpa only [e, Equiv.apply_symm_apply] using
      blockMatching_adj G z hG hM (card_groupPair I) (card_groupPair J) hd (e.symm y)
  exact squareLift_mul_at_match G z hG hM hd f.val (e.symm y) y ha

private theorem squareImageDot_eq_transport_dot (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (hd : Disjoint I.val J.val) (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) =
      (squareTransport G z hG (squareMatching G z hG hM hd) f).val ⬝ᵥ g.val := by
  rw [squareImageDot_apply]
  change squareRow G z hG I J f.val ⬝ᵥ g.val = _
  rw [squareRow_eq_transport G z hG hM hd f]

private theorem squareEven_constant_of_zero_pairing (hM : FollowsFanPairs G z hG)
    {I J : GroupPair} (hd : Disjoint I.val J.val) (f : SquareEven G z hG I)
    (hDot : ∀ g : SquareEven G z hG J,
      fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) = 0) :
    ∃ a : F2, ∀ u, f.val u = a := by
  let e := squareMatching G z hG hM hd
  let u := squareTransport G z hG e f
  obtain ⟨a, ha⟩ := square_function_constant_of_dot_zero G z hG J u.val (fun g => by
    rw [← squareImageDot_eq_transport_dot G z hG hM hd f g]
    exact hDot g)
  refine ⟨a, fun x => ?_⟩
  simpa only [u, squareTransport_apply, Equiv.symm_apply_apply] using ha (e x)

private def binaryBit (b : Bool) : F2 := if b then 1 else 0

private theorem binaryBit_add (p q : Bool) :
    (if p ≠ q then (1 : F2) else 0) = binaryBit p + binaryBit q := by
  by_cases h : p = q
  · subst q
    simp [binary_add_self]
  · obtain rfl : q = !p := (Bool.not_eq_iff.mpr h).symm
    cases p <;> simp [binaryBit]

private theorem square_adjacency_indicator (p q : Bool × Bool) :
    (if (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) then (1 : F2) else 0) =
      (binaryBit p.1 + binaryBit p.2) + (binaryBit q.1 + binaryBit q.2) := by
  have h : (if (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) then (1 : F2) else 0) =
      (if p.1 ≠ q.1 then 1 else 0) + (if p.2 ≠ q.2 then 1 else 0) := by
    by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
      simp [h₁, h₂, binary_add_self]
  rw [h, binaryBit_add, binaryBit_add]
  abel

private theorem binary_adjacency_same_square (hM : FollowsFanPairs G z hG) (I : GroupPair) :
    ∃ color : Square G z hG I → F2, ∀ u v : Square G z hG I,
      binaryAdjacencyOnParts G z (squarePlace G z hG I u) (squarePlace G z hG I v) =
        color u + color v := by
  obtain ⟨e, he⟩ := block_induces_square G z hG hM (card_groupPair I)
  refine ⟨fun u => binaryBit (e.symm u).1 + binaryBit (e.symm u).2, ?_⟩
  intro u v
  obtain ⟨p, rfl⟩ := e.surjective u
  obtain ⟨q, rfl⟩ := e.surjective v
  simpa only [binaryAdjacencyOnParts, Matrix.submatrix_apply, squarePlace, vertexParts_outer,
    SimpleGraph.adjMatrix_apply, Equiv.symm_apply_apply, he] using square_adjacency_indicator p q

private theorem squareRow_same_constant (hM : FollowsFanPairs G z hG) (I : GroupPair)
    (f : SquareEven G z hG I) : ∃ a : F2, ∀ y, squareRow G z hG I I f.val y = a := by
  obtain ⟨color, hColor⟩ := binary_adjacency_same_square G z hG hM I
  refine ⟨∑ u, color u * f.val u, fun y => ?_⟩
  rw [squareRow, matrix_mul_squareLift]
  simp_rw [hColor, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_squareEven G z hG I f, mul_zero, zero_add]

private theorem squareRow_zero_of_overlap (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (hne : I ≠ J) (hd : ¬Disjoint I.val J.val) (f : Square G z hG I → F2) :
    squareRow G z hG I J f = 0 := by
  funext y
  have hNonedge (u : Square G z hG I) : ¬G.Adj y.val.val u.val.val := by
    intro hAdj
    have h := adj_eq_or_disjoint_groups G z hG hM hAdj
    rw [(mem_block G z hG _ _).mp y.property, (mem_block G z hG _ _).mp u.property] at h
    exact h.elim (fun he => hne (Subtype.ext he.symm)) (fun hji => hd hji.symm)
  rw [squareRow, matrix_mul_squareLift]
  simp [binaryAdjacencyOnParts, squarePlace, vertexParts_outer, SimpleGraph.adjMatrix_apply, hNonedge]

private theorem squareImageDot_eq_zero_of_nondisjoint (hM : FollowsFanPairs G z hG)
    {I J : GroupPair} (hd : ¬Disjoint I.val J.val)
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) = 0 := by
  rw [squareImageDot_apply]
  change (∑ y, squareRow G z hG I J f.val y * g.val y) = 0
  by_cases hIJ : I = J
  · subst J
    obtain ⟨a, ha⟩ := squareRow_same_constant G z hG hM I f
    simp_rw [ha]
    rw [← Finset.mul_sum, sum_squareEven G z hG I g, mul_zero]
  · rw [squareRow_zero_of_overlap G z hG hM hIJ hd]
    simp

private theorem exists_disjoint_square (I : GroupPair) : ∃ J : GroupPair, Disjoint I.val J.val := by
  have hCard : (disjointGroupPairs I.val).card = 10 := by
    norm_num [card_disjointGroupPairs, card_groupPair, Nat.choose_two_right]
  have hPos : 0 < (disjointGroupPairs I.val).card := by rw [hCard]; norm_num
  obtain ⟨J, hJ⟩ := Finset.card_pos.mp hPos
  obtain ⟨hc, hd⟩ := (mem_disjointGroupPairs _ _).mp hJ
  exact ⟨⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩, hd.symm⟩

private def squareOne (I : GroupPair) : SquareEven G z hG I :=
  ⟨fun _ => 1, by
    apply LinearMap.mem_ker.mpr
    rw [squareSum_apply, Finset.sum_const, Finset.card_univ, card_square]
    decide⟩

private theorem squareOne_ne_zero (I : GroupPair) : squareOne G z hG I ≠ 0 := by
  intro h
  obtain ⟨u⟩ := square_nonempty G z hG I
  exact one_ne_zero (congrArg (fun f : SquareEven G z hG I => f.val u) h)

private theorem squareImageMap_ker (hM : FollowsFanPairs G z hG) (I : GroupPair) :
    LinearMap.ker (squareImageMap G z hG hM I) = F2 ∙ squareOne G z hG I := by
  ext f
  constructor
  · intro hf
    obtain ⟨J, hd⟩ := exists_disjoint_square I
    have hZero := LinearMap.mem_ker.mp hf
    obtain ⟨a, ha⟩ := squareEven_constant_of_zero_pairing G z hG hM hd f (fun g => by
      rw [hZero]
      simp)
    refine Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext (funext fun u => ?_)⟩
    change a * 1 = f.val u
    rw [mul_one, ha u]
  · intro hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    apply LinearMap.mem_ker.mpr
    rw [map_smul, squareImageMap_eq_zero_of_constant G z hG hM I (squareOne G z hG I) 1 (fun _ => rfl),
      smul_zero]

private theorem squareImageMap_eq_iff_sub_constant (hM : FollowsFanPairs G z hG) (I : GroupPair)
    (f g : SquareEven G z hG I) :
    squareImageMap G z hG hM I f = squareImageMap G z hG hM I g ↔
      ∃ a : F2, ∀ x, f.val x - g.val x = a := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, squareImageMap_ker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun x => ?_⟩
    have he : a * 1 = f.val x - g.val x :=
      congrArg (fun v : SquareEven G z hG I => v.val x) ha
    simpa only [mul_one] using he.symm
  · rintro ⟨a, ha⟩
    refine ⟨a, Subtype.ext (funext fun x => ?_)⟩
    change a * 1 = f.val x - g.val x
    rw [mul_one, ha x]

private theorem squareImageMap_eq_iff_dot_equal (hM : FollowsFanPairs G z hG) (I : GroupPair)
    (f g : SquareEven G z hG I) :
    squareImageMap G z hG hM I f = squareImageMap G z hG hM I g ↔
      ∀ t : SquareEven G z hG I, f.val ⬝ᵥ t.val = g.val ⬝ᵥ t.val := by
  rw [squareImageMap_eq_iff_sub_constant]
  constructor
  · rintro ⟨a, ha⟩ t
    apply sub_eq_zero.mp
    rw [← sub_dotProduct]
    change (∑ x, (f.val x - g.val x) * t.val x) = 0
    simp_rw [ha]
    rw [← Finset.mul_sum, sum_squareEven G z hG I t, mul_zero]
  · intro h
    exact square_function_constant_of_dot_zero G z hG I (f.val - g.val) (fun t => by
      rw [sub_dotProduct, h t, sub_self])

private theorem squareTransport_image_eq_iff (hM : FollowsFanPairs G z hG) {I J : GroupPair}
    (e : Square G z hG I ≃ Square G z hG J) (f g : SquareEven G z hG I) :
    squareImageMap G z hG hM J (squareTransport G z hG e f) =
      squareImageMap G z hG hM J (squareTransport G z hG e g) ↔
        squareImageMap G z hG hM I f = squareImageMap G z hG hM I g := by
  rw [squareImageMap_eq_iff_sub_constant, squareImageMap_eq_iff_sub_constant]
  simp only [squareTransport_apply]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun x => ?_⟩
    simpa only [Equiv.symm_apply_apply] using ha (e x)
  · rintro ⟨a, ha⟩
    exact ⟨a, fun x => ha (e.symm x)⟩

/-- The image of the even functions supported on one exterior square. -/
def squareBinaryPlane (hM : FollowsFanPairs G z hG) (I : FloodAsymmetryBinaryPlanes.PairIndex) :
    Submodule F2 (FiberBinaryImage G z hG hM) := LinearMap.range (squareImageMap G z hG hM I)

theorem finrank_squareBinaryPlane (hM : FollowsFanPairs G z hG) (I : FloodAsymmetryBinaryPlanes.PairIndex) :
    finrank F2 (squareBinaryPlane G z hG hM I) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (squareImageMap G z hG hM I)
  rw [squareImageMap_ker, finrank_span_singleton (squareOne_ne_zero G z hG I), finrank_squareEven] at h
  change finrank F2 (squareBinaryPlane G z hG hM I) + 1 = 3 at h
  omega

theorem squareBinaryPlane_pairing_zero (hM : FollowsFanPairs G z hG)
    (I J : FloodAsymmetryBinaryPlanes.PairIndex) (hd : ¬Disjoint I.val J.val) :
    ∀ x ∈ squareBinaryPlane G z hG hM I, ∀ y ∈ squareBinaryPlane G z hG hM J,
      fiberBinaryImageDot G z hG hM x y = 0 := by
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact squareImageDot_eq_zero_of_nondisjoint G z hG hM hd f g

theorem squareBinaryPlane_pairing_separating (hM : FollowsFanPairs G z hG)
    (I J : FloodAsymmetryBinaryPlanes.PairIndex) (hd : Disjoint I.val J.val) :
    ∀ x ∈ squareBinaryPlane G z hG hM I,
      (∀ y ∈ squareBinaryPlane G z hG hM J, fiberBinaryImageDot G z hG hM x y = 0) → x = 0 := by
  rintro _ ⟨f, rfl⟩ hZero
  obtain ⟨a, ha⟩ := squareEven_constant_of_zero_pairing G z hG hM hd f
    (fun g => hZero _ ⟨g, rfl⟩)
  exact squareImageMap_eq_zero_of_constant G z hG hM I f a ha

/-- The span of all square planes incident with one fan group. -/
def fiberBinaryGroupSpan (hM : FollowsFanPairs G z hG) (g : Fin 7) :
    Submodule F2 (FiberBinaryImage G z hG hM) :=
  FloodAsymmetryBinaryPlanes.groupSpan (squareBinaryPlane G z hG hM) g

theorem finrank_fiberBinaryGroupSpan (hM : FollowsFanPairs G z hG) (g : Fin 7) :
    finrank F2 (fiberBinaryGroupSpan G z hG hM g) = 6 :=
  FloodAsymmetryBinaryPlanes.finrank_groupSpan (squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot G z hG hM) (squareBinaryPlane_pairing_zero G z hG hM)
    (squareBinaryPlane_pairing_separating G z hG hM) (finrank_squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot_nondegenerate G z hG hM) (fiberBinaryImageDot_symm G z hG hM)
    (fiberBinaryOperator_rank G z hG hM) g

theorem fiberBinaryGroupSpan_eq_orthogonal (hM : FollowsFanPairs G z hG) (g : Fin 7) :
    fiberBinaryGroupSpan G z hG hM g =
      (fiberBinaryImageDot G z hG hM).orthogonal (fiberBinaryGroupSpan G z hG hM g) := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact FloodAsymmetryBinaryPlanes.groupSpan_isotropic (squareBinaryPlane G z hG hM)
      (fiberBinaryImageDot G z hG hM) (squareBinaryPlane_pairing_zero G z hG hM)
      (fiberBinaryImageDot_symm G z hG hM) g
  · rw [LinearMap.BilinForm.finrank_orthogonal (fiberBinaryImageDot_nondegenerate G z hG hM),
      finrank_fiberBinaryGroupSpan, fiberBinaryOperator_rank]

/-- The three planes with distinct second labels already span the full space
of the common group. -/
theorem fiberBinaryGroupSpan_eq_three (hM : FollowsFanPairs G z hG)
    {g a b c : Fin 7} (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fiberBinaryGroupSpan G z hG hM g =
      (squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf hga) ⊔
        squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf hgb)) ⊔
          squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf hgc) :=
  FloodAsymmetryBinaryPlanes.groupSpan_eq_three (squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot G z hG hM) (squareBinaryPlane_pairing_zero G z hG hM)
    (squareBinaryPlane_pairing_separating G z hG hM) (finrank_squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot_nondegenerate G z hG hM) (fiberBinaryImageDot_symm G z hG hM)
    (fiberBinaryOperator_rank G z hG hM) hga hgb hgc hab hac hbc

/-- Two different fan groups meet in the single square plane that they share. -/
theorem fiberBinaryGroupSpan_inf_eq_square (hM : FollowsFanPairs G z hG)
    {g h : Fin 7} (hgh : g ≠ h) :
    fiberBinaryGroupSpan G z hG hM g ⊓ fiberBinaryGroupSpan G z hG hM h =
      squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf hgh) :=
  FloodAsymmetryBinaryPlanes.groupSpan_inf_eq_pair (squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot G z hG hM) (squareBinaryPlane_pairing_zero G z hG hM)
    (squareBinaryPlane_pairing_separating G z hG hM) (finrank_squareBinaryPlane G z hG hM)
    (fiberBinaryImageDot_nondegenerate G z hG hM) (fiberBinaryImageDot_symm G z hG hM)
    (fiberBinaryOperator_rank G z hG hM) hgh

/-- One of the six square planes considered inside its fan-group span. -/
def squareBinaryPlaneInGroup (hM : FollowsFanPairs G z hG) (g : Fin 7) (a : {a : Fin 7 // a ≠ g}) :
    Submodule F2 (fiberBinaryGroupSpan G z hG hM g) :=
  (squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf a.property.symm)).comap
    (fiberBinaryGroupSpan G z hG hM g).subtype

/-- In a fan-group span a nonzero functional annihilates zero or two of
the six incident square planes. -/
theorem card_annihilated_squarePlanes_zero_or_two (hM : FollowsFanPairs G z hG) (g : Fin 7)
    (l : fiberBinaryGroupSpan G z hG hM g →ₗ[F2] F2) (hl : l ≠ 0) :
    let n := (FloodAsymmetryBinaryPlanes.annihilatedPlanes (squareBinaryPlaneInGroup G z hG hM g) l).card
    n = 0 ∨ n = 2 := by
  classical
  let H := fiberBinaryGroupSpan G z hG hM g
  let I := {a : Fin 7 // a ≠ g}
  let P := squareBinaryPlane G z hG hM
  let L := squareBinaryPlaneInGroup G z hG hM g
  let pair (a : I) := FloodAsymmetryBinaryPlanes.pairOf a.property.symm
  have hI : Fintype.card I = 6 := by
    change Fintype.card {a : Fin 7 // a ≠ g} = 6
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hLe (a : I) : P (pair a) ≤ H :=
    FloodAsymmetryBinaryPlanes.le_groupSpan P g (pair a) (by simp [pair, FloodAsymmetryBinaryPlanes.pairOf])
  have hDimL (a : I) : finrank F2 (L a) = 2 := by
    change finrank F2 ((P (pair a)).comap H.subtype) = 2
    rw [(Submodule.comapSubtypeEquivOfLe (hLe a)).finrank_eq]
    exact finrank_squareBinaryPlane G z hG hM (pair a)
  have hMap (a : I) : (L a).map H.subtype = P (pair a) := by
    change ((P (pair a)).comap H.subtype).map H.subtype = _
    rw [Submodule.map_comap_subtype, inf_of_le_right (hLe a)]
  have hSpan (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (L a ⊔ L b) ⊔ L c = ⊤ := by
    apply Submodule.map_injective_of_injective H.subtype_injective
    rw [Submodule.map_sup, Submodule.map_sup, hMap, hMap, hMap, Submodule.map_top, Submodule.range_subtype]
    exact (fiberBinaryGroupSpan_eq_three G z hG hM a.property.symm b.property.symm c.property.symm
      (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))).symm
  have hDirect (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      {u v w : H} (hu : u ∈ L a) (hv : v ∈ L b) (hw : w ∈ L c) (hs : u + v + w = 0) :
      u = 0 ∧ v = 0 ∧ w = 0 := by
    obtain ⟨hu₀, hv₀, hw₀⟩ := FloodAsymmetryBinaryPlanes.three_components_eq_zero P
      (fiberBinaryImageDot G z hG hM) (squareBinaryPlane_pairing_zero G z hG hM)
      (squareBinaryPlane_pairing_separating G z hG hM)
      a.property.symm b.property.symm c.property.symm (fun h => hab (Subtype.ext h))
      (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
      (show u.val ∈ P (pair a) from hu) (show v.val ∈ P (pair b) from hv) (show w.val ∈ P (pair c) from hw)
      (congrArg (fun t : H => t.val) hs)
    exact ⟨Subtype.ext hu₀, Subtype.ext hv₀, Subtype.ext hw₀⟩
  exact FloodAsymmetryBinaryPlanes.card_annihilated_planes_zero_or_two
    (finrank_fiberBinaryGroupSpan G z hG hM g) hI L hDimL hSpan hDirect l hl

/-- Let two disjoint squares use four groups, and let g, a, b be the three
remaining groups. Two nonzero vectors from the two square planes make the
same functional on the plane of {g,a} exactly when they do so on {g,b}. -/
theorem squareBinaryPlane_agreement_on_remaining_pair (hM : FollowsFanPairs G z hG)
    {I J : FloodAsymmetryBinaryPlanes.PairIndex} (hIJ : Disjoint I.val J.val)
    (g : Fin 7) (hg : g ∉ I.val ∪ J.val) (a b : {k : Fin 7 // k ≠ g}) (hab : a ≠ b)
    (ha : a.val ∉ I.val ∪ J.val) (hb : b.val ∉ I.val ∪ J.val)
    {x y : FiberBinaryImage G z hG hM}
    (hx : x ∈ squareBinaryPlane G z hG hM I) (hy : y ∈ squareBinaryPlane G z hG hM J)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    (∀ v ∈ squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf a.property.symm),
      fiberBinaryImageDot G z hG hM x v = fiberBinaryImageDot G z hG hM y v) ↔
    (∀ v ∈ squareBinaryPlane G z hG hM (FloodAsymmetryBinaryPlanes.pairOf b.property.symm),
      fiberBinaryImageDot G z hG hM x v = fiberBinaryImageDot G z hG hM y v) := by
  let H := fiberBinaryGroupSpan G z hG hM g
  let R := {k : Fin 7 // k ≠ g}
  let P := squareBinaryPlane G z hG hM
  let B := fiberBinaryImageDot G z hG hM
  let pair (c : R) := FloodAsymmetryBinaryPlanes.pairOf c.property.symm
  let L := squareBinaryPlaneInGroup G z hG hM g
  let l : H →ₗ[F2] F2 := (B (x - y)).comp H.subtype
  let zeros := FloodAsymmetryBinaryPlanes.annihilatedPlanes L l
  have hTest (c : R) : c ∈ zeros ↔ ∀ v ∈ P (pair c), B x v = B y v := by
    change c ∈ FloodAsymmetryBinaryPlanes.annihilatedPlanes L l ↔ _
    rw [FloodAsymmetryBinaryPlanes.mem_annihilatedPlanes]
    have hLe : P (pair c) ≤ H :=
      FloodAsymmetryBinaryPlanes.le_groupSpan P g (pair c) (by simp [pair, FloodAsymmetryBinaryPlanes.pairOf])
    constructor
    · intro h v hv
      have hz : B (x - y) v = 0 :=
        LinearMap.mem_ker.mp (h (show (⟨v, hLe hv⟩ : H) ∈ L c from hv))
      rw [map_sub, LinearMap.sub_apply] at hz
      exact sub_eq_zero.mp hz
    · intro h v hv
      apply LinearMap.mem_ker.mpr
      change B (x - y) v.val = 0
      rw [map_sub, LinearMap.sub_apply]
      exact sub_eq_zero.mpr (h v.val hv)
  have hDis {S : FloodAsymmetryBinaryPlanes.PairIndex} (c : R) (hgS : g ∉ S.val)
      (hcS : c.val ∉ S.val) : Disjoint S.val (pair c).val := by
    refine Finset.disjoint_left.mpr (fun k hk h => ?_)
    change k ∈ ({g, c.val} : Finset (Fin 7)) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hgS hk
    · exact hcS hk
  have hOutside (c : R) (hc : c ∈ zeros) : c.val ∉ I.val ∪ J.val := by
    intro hc'
    have hgI : g ∉ I.val := fun h => hg (Finset.mem_union_left _ h)
    have hgJ : g ∉ J.val := fun h => hg (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hc' with hi | hj
    · have hCJ : c.val ∉ J.val := fun hj => Finset.disjoint_left.mp hIJ hi hj
      have hCI : ¬Disjoint I.val (pair c).val := fun hd =>
        Finset.disjoint_left.mp hd hi (by simp [pair, FloodAsymmetryBinaryPlanes.pairOf])
      apply hy₀ (squareBinaryPlane_pairing_separating G z hG hM J (pair c) (hDis c hgJ hCJ) y hy ?_)
      intro v hv
      exact ((hTest c).mp hc v hv).symm.trans
        (squareBinaryPlane_pairing_zero G z hG hM I (pair c) hCI x hx v hv)
    · have hCI : c.val ∉ I.val := fun hi => Finset.disjoint_left.mp hIJ hi hj
      have hCJ : ¬Disjoint J.val (pair c).val := fun hd =>
        Finset.disjoint_left.mp hd hj (by simp [pair, FloodAsymmetryBinaryPlanes.pairOf])
      apply hx₀ (squareBinaryPlane_pairing_separating G z hG hM I (pair c) (hDis c hgI hCI) x hx ?_)
      intro v hv
      exact ((hTest c).mp hc v hv).trans
        (squareBinaryPlane_pairing_zero G z hG hM J (pair c) hCJ y hy v hv)
  have hComplement : (Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val) = {g, a.val, b.val} := by
    have hSub : {g, a.val, b.val} ⊆ (Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hc with rfl | rfl | rfl
      · exact hg
      · exact ha
      · exact hb
    have hCard : ({g, a.val, b.val} : Finset (Fin 7)).card = 3 :=
      Finset.card_eq_three.mpr ⟨g, a.val, b.val, a.property.symm, b.property.symm,
        (fun h => hab (Subtype.ext h)), rfl⟩
    have hC : ((Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val)).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hIJ, card_groupPair, card_groupPair]
    exact (Finset.eq_of_subset_of_card_le hSub (by rw [hC, hCard])).symm
  have hSub : zeros ⊆ {a, b} := by
    intro c hc
    have hz : c.val ∈ (Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOutside c hc⟩
    rw [hComplement] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact (hz.resolve_left c.property).imp Subtype.ext Subtype.ext
  have hl : l ≠ 0 := by
    intro he
    have hAll : (Finset.univ : Finset R) ⊆ zeros := by
      intro c _
      apply (FloodAsymmetryBinaryPlanes.mem_annihilatedPlanes L l c).mpr
      rw [he, LinearMap.ker_zero]
      exact le_top
    have hBound := Finset.card_le_card (hAll.trans hSub)
    have hCardR : Fintype.card R = 6 := by
      change Fintype.card {k : Fin 7 // k ≠ g} = 6
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Finset.card_univ, hCardR, Finset.card_pair hab] at hBound
    omega
  have hParity := card_annihilated_squarePlanes_zero_or_two G z hG hM g l hl
  change zeros.card = 0 ∨ zeros.card = 2 at hParity
  refine (hTest a).symm.trans (Iff.trans ?_ (hTest b))
  rcases hParity with hEmpty | hTwo
  · rw [Finset.card_eq_zero.mp hEmpty]
    simp
  · have he := Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hab, hTwo])
    rw [he]
    simp

private theorem squarePairings_agree_iff_transport (hM : FollowsFanPairs G z hG)
    {I J K : GroupPair} (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val)
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    (∀ v ∈ squareBinaryPlane G z hG hM K,
      fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) v =
        fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM J g) v) ↔
    squareImageMap G z hG hM K (squareTransport G z hG (squareMatching G z hG hM hIK) f) =
      squareImageMap G z hG hM K (squareTransport G z hG (squareMatching G z hG hM hJK) g) := by
  rw [squareImageMap_eq_iff_dot_equal]
  constructor
  · intro h t
    have he := h (squareImageMap G z hG hM K t) ⟨t, rfl⟩
    rw [squareImageDot_eq_transport_dot G z hG hM hIK f t,
      squareImageDot_eq_transport_dot G z hG hM hJK g t] at he
    exact he
  · rintro h _ ⟨t, rfl⟩
    rw [squareImageDot_eq_transport_dot G z hG hM hIK f t,
      squareImageDot_eq_transport_dot G z hG hM hJK g t]
    exact h t

private theorem card_complement_of_disjoint_squares {I J : GroupPair} (hIJ : Disjoint I.val J.val) :
    ((Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val)).card = 3 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hIJ, card_groupPair, card_groupPair]

private theorem thirdSquare_subset_complement {I J K : GroupPair}
    (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val) :
    K.val ⊆ (Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val) :=
  Finset.subset_sdiff.mpr ⟨Finset.subset_univ _,
    Finset.disjoint_union_right.mpr ⟨hIK.symm, hJK.symm⟩⟩

private theorem groupPair_eq_pairOf_of_mem (I : GroupPair) {g : Fin 7} (hg : g ∈ I.val) :
    ∃ a : {k : Fin 7 // k ≠ g}, I = FloodAsymmetryBinaryPlanes.pairOf a.property.symm := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp (card_groupPair I)
  have h : g = a ∨ g = b := by simpa only [he, Finset.mem_insert, Finset.mem_singleton] using hg
  rcases h with rfl | rfl
  · exact ⟨⟨b, hab.symm⟩, Subtype.ext he⟩
  · exact ⟨⟨a, hab⟩, Subtype.ext (he.trans (Finset.pair_comm _ _))⟩

private def squareTwoStep (hM : FollowsFanPairs G z hG) {I J K : GroupPair}
    (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val) (f : SquareEven G z hG I) :
    SquareEven G z hG J :=
  squareTransport G z hG (squareMatching G z hG hM hJK).symm
    (squareTransport G z hG (squareMatching G z hG hM hIK) f)

private theorem squareTwoStep_image_zero_iff (hM : FollowsFanPairs G z hG) {I J K : GroupPair}
    (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val) (f : SquareEven G z hG I) :
    squareImageMap G z hG hM J (squareTwoStep G z hG hM hIK hJK f) = 0 ↔
      squareImageMap G z hG hM I f = 0 := by
  have h₁ := squareTransport_image_eq_iff G z hG hM (squareMatching G z hG hM hIK) f 0
  have h₂ := squareTransport_image_eq_iff G z hG hM (squareMatching G z hG hM hJK).symm
    (squareTransport G z hG (squareMatching G z hG hM hIK) f) 0
  simp only [map_zero] at h₁ h₂
  exact h₂.trans h₁

/-- The transport via a third square modulo constants depends only on the
two endpoints, among the third squares disjoint from both. -/
private theorem squareTwoStep_image_eq (hM : FollowsFanPairs G z hG) {I J K L : GroupPair}
    (hIJ : Disjoint I.val J.val) (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val)
    (hIL : Disjoint I.val L.val) (hJL : Disjoint J.val L.val) (f : SquareEven G z hG I) :
    squareImageMap G z hG hM J (squareTwoStep G z hG hM hIK hJK f) =
      squareImageMap G z hG hM J (squareTwoStep G z hG hM hIL hJL f) := by
  by_cases hx : squareImageMap G z hG hM I f = 0
  · exact ((squareTwoStep_image_zero_iff G z hG hM hIK hJK f).mpr hx).trans
      ((squareTwoStep_image_zero_iff G z hG hM hIL hJL f).mpr hx).symm
  by_cases he : K = L
  · subst L
    rfl
  let S := (Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val)
  have hK : K.val ⊆ S := thirdSquare_subset_complement hIK hJK
  have hL : L.val ⊆ S := thirdSquare_subset_complement hIL hJL
  have hOverlap : ∃ v, v ∈ K.val ∧ v ∈ L.val := by
    by_contra! h
    have hd : Disjoint K.val L.val := Finset.disjoint_left.mpr h
    have hBound := Finset.card_le_card (Finset.union_subset hK hL)
    change (K.val ∪ L.val).card ≤ ((Finset.univ : Finset (Fin 7)) \ (I.val ∪ J.val)).card at hBound
    rw [Finset.card_union_of_disjoint hd, card_groupPair, card_groupPair, card_complement_of_disjoint_squares hIJ] at hBound
    omega
  obtain ⟨g, hgK, hgL⟩ := hOverlap
  have hg : g ∉ I.val ∪ J.val := (Finset.mem_sdiff.mp (hK hgK)).2
  obtain ⟨a, haEq⟩ := groupPair_eq_pairOf_of_mem K hgK
  obtain ⟨b, hbEq⟩ := groupPair_eq_pairOf_of_mem L hgL
  subst K
  subst L
  have hab : a ≠ b := fun h => he (by rw [h])
  have ha : a.val ∉ I.val ∪ J.val :=
    (Finset.mem_sdiff.mp (hK (by simp [FloodAsymmetryBinaryPlanes.pairOf]))).2
  have hb : b.val ∉ I.val ∪ J.val :=
    (Finset.mem_sdiff.mp (hL (by simp [FloodAsymmetryBinaryPlanes.pairOf]))).2
  let t := squareTwoStep G z hG hM hIK hJK f
  have hY : squareImageMap G z hG hM J t ≠ 0 := fun h =>
    hx ((squareTwoStep_image_zero_iff G z hG hM hIK hJK f).mp h)
  have hAtK := (squarePairings_agree_iff_transport G z hG hM hIK hJK f t).mpr (by
    simp only [t, squareTwoStep, squareTransport_apply_symm_apply])
  have hAtL := (squareBinaryPlane_agreement_on_remaining_pair G z hG hM hIJ g hg a b hab ha hb
    (show squareImageMap G z hG hM I f ∈ squareBinaryPlane G z hG hM I from ⟨f, rfl⟩)
    (show squareImageMap G z hG hM J t ∈ squareBinaryPlane G z hG hM J from ⟨t, rfl⟩) hx hY).mp hAtK
  have hEqL := (squarePairings_agree_iff_transport G z hG hM hIL hJL f t).mp hAtL
  have hEqJ := (squareTransport_image_eq_iff G z hG hM (squareMatching G z hG hM hJL).symm _ _).mpr hEqL
  simpa only [t, squareTwoStep, squareTransport_symm_apply_apply] using hEqJ.symm

private theorem squareLift_mulVec_fan_of_not_mem {I : GroupPair} (f : Square G z hG I → F2)
    (a : Fan G z) (ha : fanGroup G z hG a ∉ I.val) :
    (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f) (.inr (.inl a)) = 0 := by
  rw [matrix_mul_squareLift]
  apply Finset.sum_eq_zero
  intro u _
  have hNonedge : ¬ G.Adj a.val u.val.val := by
    intro he
    have hLabel : a ∈ labelsAt G z u.val.val := (mem_labelsAt G z u.val.val a).mpr he.symm
    apply ha
    rw [← (mem_block G z hG I.val u.val).mp u.property]
    exact Finset.mem_image_of_mem _ hLabel
  simp [binaryAdjacencyOnParts, squarePlace, vertexParts_fan, vertexParts_outer, SimpleGraph.adjMatrix_apply, hNonedge]

private def exteriorSquareEquiv : (Σ I : GroupPair, Square G z hG I) ≃ Outer G z :=
  Equiv.ofBijective (fun p => p.2.val) ⟨by
    rintro ⟨I, a⟩ ⟨J, b⟩ he
    have h : I = J := (square_blockIndex G z hG I a).symm.trans
      ((congrArg (blockIndex G z hG) he).trans (square_blockIndex G z hG J b))
    subst J
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext he)),
    fun u => ⟨⟨blockIndex G z hG u, ⟨u, (blockIndex_eq_iff_mem G z hG u _).mp rfl⟩⟩, rfl⟩⟩

private theorem squareImageDot_eq_sum_rows (hM : FollowsFanPairs G z hG)
    {I J : GroupPair} (hIJ : Disjoint I.val J.val)
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) =
      ∑ L : GroupPair, squareRow G z hG I L f.val ⬝ᵥ squareRow G z hG J L g.val := by
  let A := binaryAdjacencyOnParts G z
  let u := A *ᵥ squareLift G z hG I f.val
  let v := A *ᵥ squareLift G z hG J g.val
  have hEval :
      fiberBinaryImageDot G z hG hM (squareImageMap G z hG hM I f) (squareImageMap G z hG hM J g) =
        u ⬝ᵥ v :=
    quotientDot_reducedOperator_mkQ_both A (binaryPartIncidence G z hG) binaryPartQuotient
      (binaryAdjacencyOnParts_transpose G z) (binaryAdjacency_mul_partIncidence G z hG hM)
      (squareLiftEven G z hG I f) (squareLiftEven G z hG J g)
  rw [hEval]
  have hRoot : (∑ r : Unit, u (Sum.inl r) * v (Sum.inl r)) = 0 := by
    have hU : u (Sum.inl ()) = 0 := by
      change (binaryAdjacencyOnParts G z *ᵥ squareLift G z hG I f.val) (.inl ()) = 0
      rw [binaryAdjacency_mulVec_root]
      exact Finset.sum_eq_zero (fun a _ =>
        squareLift_off G z hG I f.val _ (fun x => by simp [squarePlace]))
    exact Finset.sum_eq_zero (fun r _ => by cases r; rw [hU, zero_mul])
  have hFan : (∑ a : Fan G z, u (.inr (.inl a)) * v (.inr (.inl a))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : fanGroup G z hG a ∈ I.val
    · have hb : fanGroup G z hG a ∉ J.val := fun hb => Finset.disjoint_left.mp hIJ ha hb
      have hv : v (.inr (.inl a)) = 0 := squareLift_mulVec_fan_of_not_mem G z hG g.val a hb
      rw [hv, mul_zero]
    · have hu : u (.inr (.inl a)) = 0 := squareLift_mulVec_fan_of_not_mem G z hG f.val a ha
      rw [hu, zero_mul]
  change (∑ p : Parts G z, u p * v p) = _
  simp only [Fintype.sum_sum_type, hRoot, hFan, zero_add]
  rw [← (exteriorSquareEquiv G z hG).sum_comp (fun x : Outer G z =>
    u (.inr (.inr x)) * v (.inr (.inr x))), Fintype.sum_sigma]
  rfl

private theorem dot_squareRows_eq_twoStep (hM : FollowsFanPairs G z hG)
    {I J L : GroupPair} (hIL : Disjoint I.val L.val) (hJL : Disjoint J.val L.val)
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    squareRow G z hG I L f.val ⬝ᵥ squareRow G z hG J L g.val =
      (squareTwoStep G z hG hM hIL hJL f).val ⬝ᵥ g.val := by
  rw [squareRow_eq_transport G z hG hM hIL f, squareRow_eq_transport G z hG hM hJL g]
  let e := squareMatching G z hG hM hJL
  let u := squareTransport G z hG (squareMatching G z hG hM hIL) f
  change (∑ y : Square G z hG L, u.val y * g.val (e.symm y)) = _
  rw [← e.sum_comp (fun y : Square G z hG L => u.val y * g.val (e.symm y))]
  simp only [Equiv.symm_apply_apply, squareTwoStep, dotProduct, squareTransport_apply, Equiv.symm_symm]
  rfl

private theorem dot_squareRows_zero_of_not_common (hM : FollowsFanPairs G z hG)
    {I J L : GroupPair} (hIJ : Disjoint I.val J.val)
    (hNot : ¬(Disjoint I.val L.val ∧ Disjoint J.val L.val))
    (f : SquareEven G z hG I) (g : SquareEven G z hG J) :
    squareRow G z hG I L f.val ⬝ᵥ squareRow G z hG J L g.val = 0 := by
  by_cases hIL : I = L
  · subst L
    obtain ⟨a, ha⟩ := squareRow_same_constant G z hG hM I f
    rw [squareRow_eq_transport G z hG hM hIJ.symm g]
    simp only [dotProduct, ha, ← Finset.mul_sum, sum_squareEven, mul_zero]
  by_cases hJL : J = L
  · subst L
    obtain ⟨a, ha⟩ := squareRow_same_constant G z hG hM J g
    rw [squareRow_eq_transport G z hG hM hIJ f]
    simp only [dotProduct, ha, ← Finset.sum_mul, sum_squareEven, zero_mul]
  by_cases hDis : Disjoint I.val L.val
  · rw [squareRow_zero_of_overlap G z hG hM hJL (fun h => hNot ⟨hDis, h⟩)]
    exact dotProduct_zero _
  · rw [squareRow_zero_of_overlap G z hG hM hIL hDis]
    exact zero_dotProduct _

private theorem card_common_third_squares {I J : GroupPair} (hIJ : Disjoint I.val J.val) :
    ((Finset.univ : Finset GroupPair).filter (fun L => Disjoint I.val L.val ∧ Disjoint J.val L.val)).card = 3 := by
  let s := (Finset.univ : Finset GroupPair).filter (fun L => Disjoint I.val L.val ∧ Disjoint J.val L.val)
  let t := disjointGroupPairs (I.val ∪ J.val)
  let e : ↥s ≃ ↥t :=
    { toFun := fun p => ⟨p.val.val, (mem_disjointGroupPairs _ _).mpr
          ⟨card_groupPair p.val, Finset.disjoint_union_right.mpr
            ⟨(Finset.mem_filter.mp p.property).2.1.symm, (Finset.mem_filter.mp p.property).2.2.symm⟩⟩⟩
      invFun := fun q =>
        let h := (mem_disjointGroupPairs _ _).mp q.property
        let hd := Finset.disjoint_union_right.mp h.2
        ⟨⟨q.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1.symm, hd.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change s.card = 3
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe]
  change (disjointGroupPairs (I.val ∪ J.val)).card = 3
  rw [card_disjointGroupPairs, Finset.card_union_of_disjoint hIJ, card_groupPair, card_groupPair]
  norm_num [Nat.choose_two_right]

/-- Modulo constant functions, the match through any third square agrees
with the direct matching between the two endpoints. -/
private theorem squareDirect_image_eq_twoStep (hM : FollowsFanPairs G z hG)
    {I J K : GroupPair} (hIJ : Disjoint I.val J.val)
    (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val) (f : SquareEven G z hG I) :
    squareImageMap G z hG hM J (squareTransport G z hG (squareMatching G z hG hM hIJ) f) =
      squareImageMap G z hG hM J (squareTwoStep G z hG hM hIK hJK f) := by
  apply (squareImageMap_eq_iff_dot_equal G z hG hM J _ _).mpr
  intro g
  let d := (squareTwoStep G z hG hM hIK hJK f).val ⬝ᵥ g.val
  have hSum : (∑ L : GroupPair, squareRow G z hG I L f.val ⬝ᵥ squareRow G z hG J L g.val) = d := calc
    _ = ∑ L : GroupPair, if Disjoint I.val L.val ∧ Disjoint J.val L.val then d else 0 := by
      refine Finset.sum_congr rfl (fun L _ => ?_)
      by_cases h : Disjoint I.val L.val ∧ Disjoint J.val L.val
      · rw [if_pos h, dot_squareRows_eq_twoStep G z hG hM h.1 h.2 f g]
        exact (squareImageMap_eq_iff_dot_equal G z hG hM J _ _).mp
          (squareTwoStep_image_eq G z hG hM hIJ h.1 h.2 hIK hJK f) g
      · rw [if_neg h]
        exact dot_squareRows_zero_of_not_common G z hG hM hIJ h f g
    _ = d := by
      rw [← Finset.sum_filter, Finset.sum_const, card_common_third_squares hIJ, nsmul_eq_mul,
        show ((3 : ℕ) : F2) = 1 by decide, one_mul]
  exact (squareImageDot_eq_transport_dot G z hG hM hIJ f g).symm.trans
    ((squareImageDot_eq_sum_rows G z hG hM hIJ f g).trans hSum)

private theorem squareTransport_trans {I J K : GroupPair} (e : Square G z hG I ≃ Square G z hG J)
    (d : Square G z hG J ≃ Square G z hG K) (f : SquareEven G z hG I) :
    squareTransport G z hG (e.trans d) f =
      squareTransport G z hG d (squareTransport G z hG e f) := rfl

private def squareCycle (hM : FollowsFanPairs G z hG) {I J K : GroupPair}
    (hIJ : Disjoint I.val J.val) (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val) :
    Equiv.Perm (Square G z hG I) :=
  (squareMatching G z hG hM hIJ).trans
    ((squareMatching G z hG hM hJK).trans (squareMatching G z hG hM hIK).symm)

private theorem squareCycle_image_eq (hM : FollowsFanPairs G z hG) {I J K : GroupPair}
    (hIJ : Disjoint I.val J.val) (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val)
    (f : SquareEven G z hG I) :
    squareImageMap G z hG hM I (squareTransport G z hG (squareCycle G z hG hM hIJ hIK hJK) f) =
      squareImageMap G z hG hM I f := by
  let eIK := squareMatching G z hG hM hIK
  let eJK := squareMatching G z hG hM hJK
  have hK := (squareTransport_image_eq_iff G z hG hM eJK _ _).mpr
    (squareDirect_image_eq_twoStep G z hG hM hIJ hIK hJK f)
  simp only [squareTwoStep, eJK, squareTransport_apply_symm_apply] at hK
  have hI := (squareTransport_image_eq_iff G z hG hM eIK.symm _ _).mpr hK
  simpa only [squareCycle, squareTransport_trans, eIK, squareTransport_symm_apply_apply] using hI

/-- A permutation that is trivial on even functions modulo constants and
has a fixed vertex fixes every vertex of the square. -/
private theorem squareEquiv_fixes_all_of_image_eq (hM : FollowsFanPairs G z hG) {I : GroupPair}
    (e : Equiv.Perm (Square G z hG I))
    (hImage : ∀ f : SquareEven G z hG I,
      squareImageMap G z hG hM I (squareTransport G z hG e f) =
        squareImageMap G z hG hM I f)
    (v : Square G z hG I) (hv : e v = v) : ∀ u, e u = u := by
  intro u
  by_cases hu : u = v
  · subst u
    exact hv
  let p := squareProbe G z hG I v u
  obtain ⟨a, ha⟩ := (squareImageMap_eq_iff_sub_constant G z hG hM I _ _).mp (hImage p)
  have hv' : e.symm v = v := e.injective ((e.apply_symm_apply v).trans hv.symm)
  have ha₀ : a = 0 := by
    have h := ha v
    rw [squareTransport_apply, hv', sub_self] at h
    exact h.symm
  have heq := ha (e u)
  rw [squareTransport_apply, Equiv.symm_apply_apply, ha₀] at heq
  have heq' := sub_eq_zero.mp heq
  have huv : e u ≠ v := fun h => hu (e.injective (h.trans hv.symm))
  by_contra h
  have h₁ : p.val u = 1 := by simp [p, squareProbe, hu]
  have h₂ : p.val (e u) = 0 := by simp [p, squareProbe, huv, h]
  exact one_ne_zero (h₁.symm.trans (heq'.trans h₂))

/-- Three specified squares support an exterior triangle. -/
def triangleOverSquares (I J K : FloodAsymmetryBinaryPlanes.PairIndex) : Prop :=
  ∃ (x : ↥(block G z hG I.val)) (y : ↥(block G z hG J.val)) (w : ↥(block G z hG K.val)),
    G.Adj x.val.val y.val.val ∧ G.Adj x.val.val w.val.val ∧ G.Adj y.val.val w.val.val

/-- If a triangle over three disjoint squares lifts at one vertex, it
lifts at every vertex, through the unique matches in the other two squares. -/
theorem triangleOverSquares_through_each_vertex (hM : FollowsFanPairs G z hG)
    {I J K : FloodAsymmetryBinaryPlanes.PairIndex}
    (hIJ : Disjoint I.val J.val) (hIK : Disjoint I.val K.val) (hJK : Disjoint J.val K.val)
    (hTriangle : triangleOverSquares G z hG I J K) (x : ↥(block G z hG I.val)) :
    ∃ (y : ↥(block G z hG J.val)) (w : ↥(block G z hG K.val)),
      G.Adj x.val.val y.val.val ∧ G.Adj x.val.val w.val.val ∧ G.Adj y.val.val w.val.val := by
  obtain ⟨x₀, y₀, w₀, hxy, hxw, hyw⟩ := hTriangle
  let eIJ := squareMatching G z hG hM hIJ
  let eIK := squareMatching G z hG hM hIK
  let eJK := squareMatching G z hG hM hJK
  let e := squareCycle G z hG hM hIJ hIK hJK
  have he₀ : e x₀ = x₀ := by
    have h₁ : eIJ x₀ = y₀ :=
      (blockMatching_eq_iff_adj G z hG hM (card_groupPair I) (card_groupPair J) hIJ x₀ y₀).mpr hxy
    have h₂ : eIK x₀ = w₀ :=
      (blockMatching_eq_iff_adj G z hG hM (card_groupPair I) (card_groupPair K) hIK x₀ w₀).mpr hxw
    have h₃ : eJK y₀ = w₀ :=
      (blockMatching_eq_iff_adj G z hG hM (card_groupPair J) (card_groupPair K) hJK y₀ w₀).mpr hyw
    change eIK.symm (eJK (eIJ x₀)) = x₀
    rw [h₁, h₃, ← h₂, Equiv.symm_apply_apply]
  have he : e x = x :=
    squareEquiv_fixes_all_of_image_eq G z hG hM e (squareCycle_image_eq G z hG hM hIJ hIK hJK) x₀ he₀ x
  have hMatch : eJK (eIJ x) = eIK x := by
    apply eIK.symm.injective
    rw [Equiv.symm_apply_apply]
    exact he
  exact ⟨eIJ x, eIK x,
    blockMatching_adj G z hG hM (card_groupPair I) (card_groupPair J) hIJ x,
    blockMatching_adj G z hG hM (card_groupPair I) (card_groupPair K) hIK x,
    (blockMatching_eq_iff_adj G z hG hM (card_groupPair J) (card_groupPair K) hJK _ _).mp hMatch⟩

end SquareImages

end Binary

end Exterior

section Classes

open FloodAsymmetryClassCount (AsymmetricSRG Classes isoSetoid)
open FloodAsymmetrySchurCount (classSeidelRank classSeidelRank_mk)

/-- Asymmetric classes admitting a representative with a root satisfying the fiber hypothesis. -/
abbrev ClassesWithFanPairRoot (V : Type*) [Fintype V] [DecidableEq V] :=
  {c : Classes V // ∃ (G : AsymmetricSRG V) (z : V),
    Quotient.mk (isoSetoid V) G = c ∧ FollowsFanPairs G.val z G.property.1}

/-- The rank restriction gives an upper bound on these asymmetric classes. -/
theorem card_classesWithFanPairRoot_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (ClassesWithFanPairRoot V) < 133 * 10 ^ 222 := by
  let f (c : ClassesWithFanPairRoot V) : {d : Classes V // classSeidelRank d ≤ 40} :=
    ⟨c.val, by
      obtain ⟨G, z, hEq, hM⟩ := c.property
      rw [← hEq, classSeidelRank_mk]
      exact seidel_rank_le_40_of_followsFanPairs G.val z G.property.1 hM⟩
  have hInj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun d : {d : Classes V // classSeidelRank d ≤ 40} => d.val) h)
  exact (Nat.card_le_card_of_injective f hInj).trans_lt
    (FloodAsymmetryRankReduction.card_classes_of_rank_le_40_lt V)

end Classes

end

end FloodAsymmetryFiberRank
end

section

/-!
# Triangles of disjoint exterior squares

The uniform lifting theorem transfers uniqueness of triangles in the graph
to the squares. The two triangle covers associated to two distinct omitted
groups then produce disjoint perfect pairings of the Kneser graph on the
five common groups.
-/

namespace FloodAsymmetryFiberTriangles

open FloodGraphFoundation FloodAsymmetryRootCount FloodAsymmetryRootFrame
open FloodAsymmetryFiberCover FloodAsymmetryFiberRank FloodAsymmetryBinaryPlanes
open FloodAsymmetryPairings (Pairing)

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private abbrev Square (I : PairIndex) := ↥(block G z hG I.val)

private theorem card_pairIndex (I : PairIndex) : I.val.card = 2 :=
  (Finset.mem_powersetCard.mp I.property).2

private theorem ne_of_disjoint_indices {I J : PairIndex} (hd : Disjoint I.val J.val) : I ≠ J := by
  rintro rfl
  have h := card_pairIndex I
  rw [disjoint_self.mp hd] at h
  simp at h

private theorem nonempty_square (I : PairIndex) : Nonempty (Square G z hG I) :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, card_block G z hG (card_pairIndex I)]; decide)

private def indexOf (x : Outer G z) : PairIndex :=
  ⟨labelGroups G z hG x,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_labelGroups G z hG x⟩⟩

private theorem labels_in_square (I : PairIndex) (x : Square G z hG I) :
    labelGroups G z hG x.val = I.val := (mem_block G z hG I.val x.val).mp x.property

private theorem index_in_square (I : PairIndex) (x : Square G z hG I) :
    indexOf G z hG x.val = I := Subtype.ext (labels_in_square G z hG I x)

private def pointInSquare (x : Outer G z) : Square G z hG (indexOf G z hG x) :=
  ⟨x, (mem_block G z hG _ x).mpr rfl⟩

private theorem common_vertex_exterior {I J : PairIndex} (hd : Disjoint I.val J.val)
    (x : Square G z hG I) (y : Square G z hG J) {w : V}
    (hx : G.Adj x.val.val w) (hy : G.Adj y.val.val w) :
    w ∈ exterior G z := by
  apply (mem_exterior G).mpr
  constructor
  · intro he
    subst w
    exact ((mem_exterior G).mp x.val.property).2 hx.symm
  · intro hw
    let a : Fan G z := ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr hw⟩
    have haI : fanGroup G z hG a ∈ I.val := by
      rw [← labels_in_square G z hG I x]
      exact Finset.mem_image_of_mem _ ((mem_labelsAt G z x.val.val a).mpr hx)
    have haJ : fanGroup G z hG a ∈ J.val := by
      rw [← labels_in_square G z hG J y]
      exact Finset.mem_image_of_mem _ ((mem_labelsAt G z y.val.val a).mpr hy)
    exact Finset.disjoint_left.mp hd haI haJ

private theorem disjoint_index_of_common_vertex (hM : FollowsFanPairs G z hG)
    {I J : PairIndex} (hd : Disjoint I.val J.val) (x : Square G z hG I) (y : Square G z hG J)
    (w : Outer G z) (hxy : G.Adj x.val.val y.val.val) (hxw : G.Adj x.val.val w.val)
    (hyw : G.Adj y.val.val w.val) : Disjoint I.val (indexOf G z hG w).val := by
  have h := adj_eq_or_disjoint_groups G z hG hM hxw
  rw [labels_in_square G z hG I x] at h
  apply h.resolve_left
  intro he
  let u : Square G z hG I := ⟨w, (mem_block G z hG _ w).mpr he.symm⟩
  have h₁ := (blockMatching_eq_iff_adj G z hG hM (card_pairIndex J) (card_pairIndex I) hd.symm y u).mpr hyw
  have h₂ := (blockMatching_eq_iff_adj G z hG hM (card_pairIndex J) (card_pairIndex I) hd.symm y x).mpr hxy.symm
  have hwx : w.val = x.val.val := congrArg (fun v : Square G z hG I => v.val.val) (h₁.symm.trans h₂)
  simp [hwx] at hxw

/-- Every pair of disjoint squares is in exactly one triangle of squares
that supports a triangle in the original graph. -/
theorem existsUnique_third_square (hM : FollowsFanPairs G z hG)
    {I J : PairIndex} (hd : Disjoint I.val J.val) :
    ∃! K : PairIndex, Disjoint I.val K.val ∧ Disjoint J.val K.val ∧ triangleOverSquares G z hG I J K := by
  obtain ⟨x⟩ := nonempty_square G z hG I
  let y := blockMatching G z hG hM (card_pairIndex I) (card_pairIndex J) hd x
  have hxy := blockMatching_adj G z hG hM (card_pairIndex I) (card_pairIndex J) hd x
  obtain ⟨w, hw, _⟩ := local_matching G hG hxy
  let u : Outer G z := ⟨w, common_vertex_exterior G z hG hd x y hw.1 hw.2⟩
  let K := indexOf G z hG u
  have hIK := disjoint_index_of_common_vertex G z hG hM hd x y u hxy hw.1 hw.2
  have hJK := disjoint_index_of_common_vertex G z hG hM hd.symm y x u hxy.symm hw.2 hw.1
  refine ⟨K, ⟨hIK, hJK, x, y, pointInSquare G z hG u, hxy, hw.1, hw.2⟩, ?_⟩
  intro L hL
  obtain ⟨b, c, hxb, hxc, hbc⟩ :=
    triangleOverSquares_through_each_vertex G z hG hM hd hL.1 hL.2.1 hL.2.2 x
  have heb : y = b :=
    (blockMatching_eq_iff_adj G z hG hM (card_pairIndex I) (card_pairIndex J) hd x b).mpr hxb
  have hYc : G.Adj y.val.val c.val.val := by rw [heb]; exact hbc
  have hec : w = c.val.val :=
    adjacent_common_unique G hG hxy hw.1 hw.2 hxc hYc
  exact (index_in_square G z hG L c).symm.trans (congrArg (indexOf G z hG) (Subtype.ext hec.symm))

/-- A triangle of disjoint squares that supports a triangle of the graph
and avoids the specified group. -/
structure SquareTriangleAvoiding (g : Fin 7) (I J K : PairIndex) : Prop where
  disjoint_ij : Disjoint I.val J.val
  disjoint_ik : Disjoint I.val K.val
  disjoint_jk : Disjoint J.val K.val
  avoids_i : g ∉ I.val
  avoids_j : g ∉ J.val
  avoids_k : g ∉ K.val
  lifts : triangleOverSquares G z hG I J K

theorem SquareTriangleAvoiding.swap_tail {g : Fin 7} {I J K : PairIndex}
    (h : SquareTriangleAvoiding G z hG g I J K) :
    SquareTriangleAvoiding G z hG g I K J := by
  obtain ⟨x, y, w, hxy, hxw, hyw⟩ := h.lifts
  exact ⟨h.disjoint_ik, h.disjoint_ij, h.disjoint_jk.symm, h.avoids_i, h.avoids_k, h.avoids_j,
    x, w, y, hxw, hxy, hyw.symm⟩

theorem SquareTriangleAvoiding.swap_first {g : Fin 7} {I J K : PairIndex}
    (h : SquareTriangleAvoiding G z hG g I J K) :
    SquareTriangleAvoiding G z hG g J I K := by
  obtain ⟨x, y, w, hxy, hxw, hyw⟩ := h.lifts
  exact ⟨h.disjoint_ij.symm, h.disjoint_jk, h.disjoint_ik, h.avoids_j, h.avoids_i, h.avoids_k,
    y, x, w, hxy.symm, hyw, hxw⟩

private theorem squareTriangleAvoiding_union {g : Fin 7} {I J K : PairIndex}
    (h : SquareTriangleAvoiding G z hG g I J K) :
    I.val ∪ J.val ∪ K.val = (Finset.univ : Finset (Fin 7)).erase g := by
  have hSub : I.val ∪ J.val ∪ K.val ⊆ (Finset.univ : Finset (Fin 7)).erase g := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    simp [Finset.mem_union, h.avoids_i, h.avoids_j, h.avoids_k] at hi
  apply Finset.eq_of_subset_of_card_le hSub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h.disjoint_ik, h.disjoint_jk⟩),
    Finset.card_union_of_disjoint h.disjoint_ij, card_pairIndex, card_pairIndex, card_pairIndex,
    Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, Fintype.card_fin]

theorem exists_squareTriangleAvoiding (hM : FollowsFanPairs G z hG)
    (g : Fin 7) {I : PairIndex} (hg : g ∉ I.val) :
    ∃ J K : PairIndex, SquareTriangleAvoiding G z hG g I J K := by
  obtain ⟨x⟩ := nonempty_square G z hG I
  have hx : x.val ∈ disjointExterior G z hG {g} :=
    (mem_disjointExterior_singleton G z hG g x.val).mpr (by rwa [labels_in_square G z hG I x])
  obtain ⟨T, ⟨hT, hxT⟩, _⟩ := existsUnique_triangle_avoiding G z hG hM x.val hx
  obtain ⟨hSub, hCard, hPair⟩ := (mem_trianglesAvoiding G z hG g T).mp hT
  have hTwo : (T.erase x.val).card = 2 := by rw [Finset.card_erase_of_mem hxT, hCard]
  obtain ⟨y, w, hyw, hRest⟩ := Finset.card_eq_two.mp hTwo
  have hy : y ∈ T.erase x.val := by rw [hRest]; simp
  have hw : w ∈ T.erase x.val := by rw [hRest]; simp
  obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
  obtain ⟨hwx, hwT⟩ := Finset.mem_erase.mp hw
  have hxy := hPair hxT hyT hyx.symm
  have hxw := hPair hxT hwT hwx.symm
  have hyw' := hPair hyT hwT hyw
  have hI := labels_in_square G z hG I x
  have hIJ : Disjoint I.val (labelGroups G z hG y) := by rw [← hI]; exact hxy.2
  have hIK : Disjoint I.val (labelGroups G z hG w) := by rw [← hI]; exact hxw.2
  exact ⟨indexOf G z hG y, indexOf G z hG w,
    hIJ, hIK, hyw'.2, hg,
    (mem_disjointExterior_singleton G z hG g y).mp (hSub hyT),
    (mem_disjointExterior_singleton G z hG g w).mp (hSub hwT),
    x, pointInSquare G z hG y, pointInSquare G z hG w, hxy.1, hxw.1, hyw'.1⟩

private theorem neighbours_of_squareTriangleAvoiding (hM : FollowsFanPairs G z hG)
    {g : Fin 7} {I J K : PairIndex} (h : SquareTriangleAvoiding G z hG g I J K)
    (x : Square G z hG I) :
    (triangleNeighboursAvoiding G z hG x.val g).image (indexOf G z hG) = {J, K} := by
  obtain ⟨y, w, hxy, hxw, hyw⟩ := triangleOverSquares_through_each_vertex G z hG hM
    h.disjoint_ij h.disjoint_ik h.disjoint_jk h.lifts x
  have hi := labels_in_square G z hG I x
  have hj := labels_in_square G z hG J y
  have hk := labels_in_square G z hG K w
  have hry : y.val ∈ residualExterior G z x.val :=
    residualExterior_of_adj_disjoint G z hG hxy (by rw [hi, hj]; exact h.disjoint_ij)
  have hrw : w.val ∈ residualExterior G z x.val :=
    residualExterior_of_adj_disjoint G z hG hxw (by rw [hi, hk]; exact h.disjoint_ik)
  have hgI : g ∉ labelGroups G z hG x.val := by rw [hi]; exact h.avoids_i
  have hgJ : g ∉ labelGroups G z hG y.val := by rw [hj]; exact h.avoids_j
  have hgK : g ∉ labelGroups G z hG w.val := by rw [hk]; exact h.avoids_k
  have hy : y.val ∈ triangleNeighboursAvoiding G z hG x.val g :=
    (mem_triangleNeighboursAvoiding G z hG x.val y.val g).mpr ⟨hry, hgJ, w.val, hrw, hyw, hgK⟩
  have hw : w.val ∈ triangleNeighboursAvoiding G z hG x.val g :=
    (mem_triangleNeighboursAvoiding G z hG x.val w.val g).mpr ⟨hrw, hgK, y.val, hry, hyw.symm, hgJ⟩
  have hNe : y.val ≠ w.val := fun he =>
    ne_of_disjoint_indices h.disjoint_jk ((index_in_square G z hG J y).symm.trans
      ((congrArg (indexOf G z hG) he).trans (index_in_square G z hG K w)))
  have hEq : ({y.val, w.val} : Finset (Outer G z)) = triangleNeighboursAvoiding G z hG x.val g := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.elim (fun he => he ▸ hy) (fun he => he ▸ hw)
    · rw [Finset.card_pair hNe, card_triangleNeighboursAvoiding G z hG hM x.val hgI]
  rw [← hEq, Finset.image_insert, Finset.image_singleton, index_in_square G z hG J y,
    index_in_square G z hG K w]

theorem squareTriangleAvoiding_unique_pair (hM : FollowsFanPairs G z hG)
    {g : Fin 7} {I J K J' K' : PairIndex}
    (h : SquareTriangleAvoiding G z hG g I J K) (h' : SquareTriangleAvoiding G z hG g I J' K') :
    ({J, K} : Finset PairIndex) = {J', K'} := by
  obtain ⟨x⟩ := nonempty_square G z hG I
  exact (neighbours_of_squareTriangleAvoiding G z hG hM h x).symm.trans
    (neighbours_of_squareTriangleAvoiding G z hG hM h' x)

/-- The square indices contained in the five groups different from g and h. -/
abbrev CommonSquare (g h : Fin 7) := {I : PairIndex // g ∉ I.val ∧ h ∉ I.val}

private theorem third_square_contains_other_group {g h : Fin 7} (hgh : g ≠ h) {I J K : PairIndex}
    (hI : h ∉ I.val) (hJ : h ∉ J.val) (T : SquareTriangleAvoiding G z hG g I J K) : h ∈ K.val := by
  have hh : h ∈ I.val ∪ J.val ∪ K.val := by
    rw [squareTriangleAvoiding_union G z hG T]
    exact Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_univ _⟩
  simpa [Finset.mem_union, hI, hJ] using hh

private theorem existsUnique_common_partner (hM : FollowsFanPairs G z hG)
    {g h : Fin 7} (hgh : g ≠ h) (I : CommonSquare g h) :
    ∃! J : CommonSquare g h, ∃ K : PairIndex, SquareTriangleAvoiding G z hG g I.val J.val K := by
  obtain ⟨J, K, hT⟩ := exists_squareTriangleAvoiding G z hG hM g I.property.1
  have hExists : ∃ J : CommonSquare g h, ∃ K, SquareTriangleAvoiding G z hG g I.val J.val K := by
    by_cases hK : h ∈ K.val
    · exact ⟨⟨J, hT.avoids_j, fun hJ => Finset.disjoint_left.mp hT.disjoint_jk hJ hK⟩, K, hT⟩
    · exact ⟨⟨K, hT.avoids_k, hK⟩, J, hT.swap_tail G z hG⟩
  obtain ⟨L, M, X⟩ := hExists
  refine ⟨L, ⟨M, X⟩, ?_⟩
  intro P hP
  obtain ⟨Q, Y⟩ := hP
  have hPair := squareTriangleAvoiding_unique_pair G z hG hM Y X
  have hPM : P.val ∈ ({L.val, M} : Finset PairIndex) := by rw [← hPair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hPM
  apply Subtype.ext
  rcases hPM with he | he
  · exact he
  · exfalso
    exact P.property.2 (he.symm ▸ third_square_contains_other_group G z hG hgh I.property.2 L.property.2 X)

private def commonPairing (hM : FollowsFanPairs G z hG) {g h : Fin 7} (hgh : g ≠ h) :
    Pairing (CommonSquare g h) where
  partner I := (existsUnique_common_partner G z hG hM hgh I).choose
  involutive I := by
    obtain ⟨K, hT⟩ := (existsUnique_common_partner G z hG hM hgh I).choose_spec.1
    exact ((existsUnique_common_partner G z hG hM hgh _).choose_spec.2 I ⟨K, hT.swap_first G z hG⟩).symm
  ne_self I := by
    obtain ⟨K, hT⟩ := (existsUnique_common_partner G z hG hM hgh I).choose_spec.1
    exact fun he => ne_of_disjoint_indices hT.disjoint_ij (congrArg Subtype.val he).symm

private theorem commonPairing_lifts (hM : FollowsFanPairs G z hG) {g h : Fin 7} (hgh : g ≠ h)
    (I : CommonSquare g h) :
    ∃ K, SquareTriangleAvoiding G z hG g I.val ((commonPairing G z hG hM hgh).partner I).val K :=
  (existsUnique_common_partner G z hG hM hgh I).choose_spec.1

/-- The triangle structure supplies two perfect pairings of the Kneser graph
on the five common groups, with no edge in common. -/
theorem exists_disjoint_common_pairings (hM : FollowsFanPairs G z hG) {g h : Fin 7} (hgh : g ≠ h) :
    ∃ p q : Pairing (CommonSquare g h),
      (∀ I, Disjoint I.val.val (p.partner I).val.val) ∧
      (∀ I, Disjoint I.val.val (q.partner I).val.val) ∧
      (∀ I, p.partner I ≠ q.partner I) := by
  let e : CommonSquare g h ≃ CommonSquare h g :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => and_comm)
  let p := commonPairing G z hG hM hgh
  let r := commonPairing G z hG hM hgh.symm
  let q : Pairing (CommonSquare g h) :=
    ⟨fun I => e.symm (r.partner (e I)),
      fun I => by
        change e.symm (r.partner (e (e.symm (r.partner (e I))))) = I
        rw [Equiv.apply_symm_apply, r.involutive (e I), Equiv.symm_apply_apply],
      fun I he => r.ne_self (e I) (e.symm_apply_eq.mp he)⟩
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro I
    obtain ⟨K, T⟩ := commonPairing_lifts G z hG hM hgh I
    exact T.disjoint_ij
  · intro I
    obtain ⟨K, T⟩ := commonPairing_lifts G z hG hM hgh.symm (e I)
    exact T.disjoint_ij
  · intro I he
    obtain ⟨K, T⟩ := commonPairing_lifts G z hG hM hgh I
    obtain ⟨L, U⟩ := commonPairing_lifts G z hG hM hgh.symm (e I)
    have U' : SquareTriangleAvoiding G z hG h I.val (q.partner I).val L := U
    rw [← he] at U'
    obtain ⟨M, _, hUnique⟩ := existsUnique_third_square G z hG hM T.disjoint_ij
    have hKL : K = L :=
      (hUnique K ⟨T.disjoint_ik, T.disjoint_jk, T.lifts⟩).trans
        (hUnique L ⟨U'.disjoint_ik, U'.disjoint_jk, U'.lifts⟩).symm
    have hh := third_square_contains_other_group G z hG hgh I.property.2 (p.partner I).property.2 T
    exact U'.avoids_k (hKL ▸ hh)

private def commonSquareEquiv (g h : Fin 7) :
    CommonSquare g h ≃
      FloodAsymmetryKneserPairings.PairsIn ((Finset.univ : Finset (Fin 7)) \ {g, h}) where
  toFun I := ⟨I.val.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, by
      simp [Finset.disjoint_insert_right, Finset.disjoint_singleton_right, I.property.1, I.property.2]⟩,
      card_pairIndex I.val⟩⟩
  invFun I :=
    let hi := Finset.mem_powersetCard.mp I.property
    ⟨⟨I.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hi.2⟩⟩,
      fun hg => (Finset.mem_sdiff.mp (hi.1 hg)).2 (by simp),
      fun hh => (Finset.mem_sdiff.mp (hi.1 hh)).2 (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def relabelPairing {X Y : Type*} (e : X ≃ Y) (p : Pairing X) : Pairing Y where
  partner y := e (p.partner (e.symm y))
  involutive y := by
    change e (p.partner (e.symm (e (p.partner (e.symm y))))) = y
    rw [Equiv.symm_apply_apply, p.involutive (e.symm y), Equiv.apply_symm_apply]
  ne_self y he := p.ne_self (e.symm y) (e.injective (he.trans (e.apply_symm_apply y).symm))

/-- No root in a Conway graph has the fan-pair matching structure. -/
theorem not_followsFanPairs : ¬ FollowsFanPairs G z hG := by
  intro hM
  let g : Fin 7 := 0
  let h : Fin 7 := 1
  have hgh : g ≠ h := by decide
  let S := (Finset.univ : Finset (Fin 7)) \ {g, h}
  have hS : S.card = 5 := by
    change ((Finset.univ : Finset (Fin 7)) \ {g, h}).card = 5
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hgh]
  obtain ⟨p, q, hp, hq, hSep⟩ := exists_disjoint_common_pairings G z hG hM hgh
  let e := commonSquareEquiv g h
  apply FloodAsymmetryKneserPairings.no_disjoint_pairings hS (relabelPairing e p) (relabelPairing e q)
  · intro I
    exact hp (e.symm I)
  · intro I
    exact hq (e.symm I)
  · intro I he
    exact hSep (e.symm I) (e.injective he)

end

end FloodAsymmetryFiberTriangles
end

section

/-!
# Forced defects in the rooted fiber matchings

The actual matching of a fiber can be compared to the matching induced
by the seven pairs of the fan. Two adjacent fan vertices also have a
perfect matching between their disjoint exterior fibers. In label
coordinates its moved points are exactly the failures of the predicted
edges through the other labels.
-/

namespace FloodAsymmetryFiberDefects

open FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryRootCount
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover
open FloodAsymmetryPairings (Pairing)
open scoped BigOperators

noncomputable section

/-- Expected pairs whose two endpoints are matched differently. -/
def missingPairs {A : Type*} [DecidableEq A] [Fintype A] (actual expected : Pairing A) :
    Finset (Finset A) :=
  (Finset.univ.filter (fun x => actual.partner x ≠ expected.partner x)).image
    (fun x => {x, expected.partner x})

theorem two_le_card_missingPairs {A : Type*} [DecidableEq A] [Fintype A]
    (actual expected : Pairing A) {x : A} (hx : actual.partner x ≠ expected.partner x) :
    2 ≤ (missingPairs actual expected).card := by
  let y := actual.partner x
  have hy : actual.partner y ≠ expected.partner y := by
    intro he
    have hyx : expected.partner y = x := he.symm.trans (actual.involutive x)
    exact hx ((expected.involutive y).symm.trans (congrArg expected.partner hyx))
  have hmem (t : A) (ht : actual.partner t ≠ expected.partner t) :
      ({t, expected.partner t} : Finset A) ∈ missingPairs actual expected :=
    Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hne : ({x, expected.partner x} : Finset A) ≠ {y, expected.partner y} := by
    intro he
    have hyin : y ∈ ({x, expected.partner x} : Finset A) := by rw [he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyin
    exact hyin.elim (actual.ne_self x) hx
  have hcard := Finset.one_lt_card.mpr ⟨_, hmem x hx, _, hmem y hy, hne⟩
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private abbrev mate := (fanPairing G hG z).partner

/-- Possible second labels on the exterior fiber through a fixed fan vertex. -/
abbrev FiberLabels (a : Fan G z) := {b : Fan G z // fanGroup G z hG b ≠ fanGroup G z hG a}

private theorem label_ne (a : Fan G z) (b : FiberLabels G z hG a) : b.val ≠ a :=
  fun he => b.property (congrArg (fanGroup G z hG) he)

private theorem label_nonadjacent (a : Fan G z) (b : FiberLabels G z hG a) :
    ¬G.Adj a.val b.val.val := by
  intro h
  have he := (fanPairing_adj G hG z a b.val).mp h
  exact b.property ((congrArg (fanGroup G z hG) he).symm.trans (fanGroup_mate G z hG a))

/-- The unique exterior vertex whose labels are the two given fan vertices. -/
def fiberVertex (a : Fan G z) (b : FiberLabels G z hG a) : Outer G z :=
  (exists_outer_with_labels G z hG a b.val (label_ne G z hG a b).symm (label_nonadjacent G z hG a b)).choose

theorem labelsAt_fiberVertex (a : Fan G z) (b : FiberLabels G z hG a) :
    labelsAt G z (fiberVertex G z hG a b).val = {a, b.val} :=
  (exists_outer_with_labels G z hG a b.val (label_ne G z hG a b).symm (label_nonadjacent G z hG a b)).choose_spec

theorem fiberVertex_adj_first (a : Fan G z) (b : FiberLabels G z hG a) :
    G.Adj (fiberVertex G z hG a b).val a.val :=
  (mem_labelsAt G z _ a).mp (by rw [labelsAt_fiberVertex]; simp)

theorem fiberVertex_adj_second (a : Fan G z) (b : FiberLabels G z hG a) :
    G.Adj (fiberVertex G z hG a b).val b.val.val :=
  (mem_labelsAt G z _ b.val).mp (by rw [labelsAt_fiberVertex]; simp)

theorem fiberVertex_injective (a : Fan G z) : Function.Injective (fiberVertex G z hG a) := by
  intro b c he
  have h : b.val ∈ labelsAt G z (fiberVertex G z hG a c).val := by
    rw [← he, labelsAt_fiberVertex]
    simp
  rw [labelsAt_fiberVertex, Finset.mem_insert, Finset.mem_singleton] at h
  exact Subtype.ext (h.resolve_left (label_ne G z hG a b))

/-- Reverse the two labels of a vertex. -/
def swapLabel (a : Fan G z) (b : FiberLabels G z hG a) : FiberLabels G z hG b.val :=
  ⟨a, b.property.symm⟩

theorem fiberVertex_swap (a : Fan G z) (b : FiberLabels G z hG a) :
    fiberVertex G z hG a b = fiberVertex G z hG b.val (swapLabel G z hG a b) := by
  apply labelsAt_injective G z hG
  change labelsAt G z (fiberVertex G z hG a b).val =
    labelsAt G z (fiberVertex G z hG b.val (swapLabel G z hG a b)).val
  rw [labelsAt_fiberVertex, labelsAt_fiberVertex]
  exact Finset.pair_comm _ _

theorem exists_fiberVertex_of_adj (a : Fan G z) (x : Outer G z) (ha : G.Adj x.val a.val) :
    ∃ b : FiberLabels G z hG a, fiberVertex G z hG a b = x := by
  have ha' := (mem_labelsAt G z x.val a).mpr ha
  obtain ⟨b, hne, he⟩ := exists_other_label G z hG x a ha'
  have hb : b ∈ labelsAt G z x.val := by rw [he]; simp
  let c : FiberLabels G z hG a := ⟨b, ne_group_of_labels G z hG x hb ha' hne.symm⟩
  exact ⟨c, labelsAt_injective G z hG ((labelsAt_fiberVertex G z hG a c).trans he.symm)⟩

private theorem existsUnique_fiber_partner (a : Fan G z) (b : FiberLabels G z hG a) :
    ∃! c : FiberLabels G z hG a, G.Adj (fiberVertex G z hG a b).val (fiberVertex G z hG a c).val := by
  let x := fiberVertex G z hG a b
  obtain ⟨y, hy, hUnique⟩ := existsUnique_shared_label_neighbor G hG
    ((mem_exterior G).mp x.property).1 (fan_adj G a) (fiberVertex_adj_first G z hG a b)
  have hyne : z ≠ y := fun he => ((mem_exterior G).mp x.property).2 (he.symm ▸ hy.1.symm)
  let u : Outer G z := ⟨y, (mem_exterior G).mpr ⟨hyne, hy.2.1⟩⟩
  obtain ⟨c, hc⟩ := exists_fiberVertex_of_adj G z hG a u hy.2.2.symm
  refine ⟨c, ?_, ?_⟩
  · change G.Adj x.val (fiberVertex G z hG a c).val
    rw [hc]
    exact hy.1
  · intro d hd
    have he : (fiberVertex G z hG a d).val = y := hUnique _
      ⟨hd, ((mem_exterior G).mp (fiberVertex G z hG a d).property).2,
        (fiberVertex_adj_first G z hG a d).symm⟩
    apply fiberVertex_injective G z hG a
    exact (Subtype.ext he).trans hc.symm

/-- The adjacency pairing through a fan vertex in second-label coordinates. -/
def actualFiberPairing (a : Fan G z) : Pairing (FiberLabels G z hG a) where
  partner b := (existsUnique_fiber_partner G z hG a b).choose
  involutive b := by
    let c := (existsUnique_fiber_partner G z hG a b).choose
    have hc := (existsUnique_fiber_partner G z hG a b).choose_spec.1
    exact ((existsUnique_fiber_partner G z hG a c).choose_spec.2 _ hc.symm).symm
  ne_self b he :=
    ((existsUnique_fiber_partner G z hG a b).choose_spec.1).ne (congrArg (fun t =>
      (fiberVertex G z hG a t).val) he.symm)

theorem actualFiberPairing_eq_iff_adj (a : Fan G z) (b c : FiberLabels G z hG a) :
    (actualFiberPairing G z hG a).partner b = c ↔
      G.Adj (fiberVertex G z hG a b).val (fiberVertex G z hG a c).val := by
  have hs := (existsUnique_fiber_partner G z hG a b).choose_spec
  exact ⟨fun he => he ▸ hs.1, fun ha => (hs.2 c ha).symm⟩

/-- The expected second-label pairing obtained by restricting the fan pairing. -/
def expectedFiberPairing (a : Fan G z) : Pairing (FiberLabels G z hG a) where
  partner b := ⟨mate G z hG b.val, by rw [fanGroup_mate]; exact b.property⟩
  involutive b := Subtype.ext ((fanPairing G hG z).involutive b.val)
  ne_self b he := (fanPairing G hG z).ne_self b.val (congrArg Subtype.val he)

/-- A fiber is defective if at least one edge predicted by the fan pairing
is absent. -/
def BadFiber (a : Fan G z) : Prop :=
  ∃ b : FiberLabels G z hG a,
    ¬G.Adj (fiberVertex G z hG a b).val
      (fiberVertex G z hG a ((expectedFiberPairing G z hG a).partner b)).val

theorem good_fiber_adj {a : Fan G z} (ha : ¬ BadFiber G z hG a) (b : FiberLabels G z hG a) :
    G.Adj (fiberVertex G z hG a b).val
      (fiberVertex G z hG a ((expectedFiberPairing G z hG a).partner b)).val := by
  by_contra h
  exact ha ⟨b, h⟩

theorem followsFanPairs_iff_no_bad_fiber :
    FollowsFanPairs G z hG ↔ ∀ a : Fan G z, ¬ BadFiber G z hG a := by
  constructor
  · rintro h a ⟨b, hb⟩
    exact hb (h (labelsAt_fiberVertex G z hG a b)
      (labelsAt_fiberVertex G z hG a ((expectedFiberPairing G z hG a).partner b)))
  · intro h x y a b hx hy
    have hne : a ≠ b := by
      intro he
      have hc := card_labelsAt G z hG x
      rw [hx, he] at hc
      simp at hc
    have hGroup : fanGroup G z hG b ≠ fanGroup G z hG a :=
      ne_group_of_labels G z hG x (by rw [hx]; simp) (by rw [hx]; simp) hne.symm
    let c : FiberLabels G z hG a := ⟨b, hGroup⟩
    have hxe : fiberVertex G z hG a c = x :=
      labelsAt_injective G z hG ((labelsAt_fiberVertex G z hG a c).trans hx.symm)
    have hye : fiberVertex G z hG a ((expectedFiberPairing G z hG a).partner c) = y :=
      labelsAt_injective G z hG ((labelsAt_fiberVertex G z hG a _).trans hy.symm)
    have hc := good_fiber_adj G z hG (h a) c
    rwa [hxe, hye] at hc

theorem exists_bad_fiber : ∃ a : Fan G z, BadFiber G z hG a := by
  by_contra! h
  exact FloodAsymmetryFiberTriangles.not_followsFanPairs G z hG
    ((followsFanPairs_iff_no_bad_fiber G z hG).mpr h)

theorem two_le_missing_pairs_of_bad_fiber {a : Fan G z} (h : BadFiber G z hG a) :
    2 ≤ (missingPairs (actualFiberPairing G z hG a) (expectedFiberPairing G z hG a)).card := by
  obtain ⟨b, hb⟩ := h
  exact two_le_card_missingPairs _ _ (fun he =>
    hb ((actualFiberPairing_eq_iff_adj G z hG a b _).mp he))

private theorem fan_ne_outer (a : Fan G z) (x : Outer G z) : a.val ≠ x.val :=
  fun he => ((mem_exterior G).mp x.property).2 (he ▸ fan_adj G a)

private theorem fiberVertex_not_adj_mate (a : Fan G z) (b : FiberLabels G z hG a) :
    ¬ G.Adj (fiberVertex G z hG a b).val (mate G z hG a).val := by
  intro h
  have hm := (mem_labelsAt G z _ (mate G z hG a)).mpr h
  rw [labelsAt_fiberVertex, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with he | he
  · exact (fanPairing G hG z).ne_self a he
  · exact b.property ((congrArg (fanGroup G z hG) he).symm.trans (fanGroup_mate G z hG a))

private theorem existsUnique_partner_across_mates (a a' : Fan G z)
    (haa' : G.Adj a.val a'.val) (b : FiberLabels G z hG a) :
    ∃! c : FiberLabels G z hG a',
      G.Adj (fiberVertex G z hG a b).val (fiberVertex G z hG a' c).val := by
  let x := fiberVertex G z hG a b
  have hm := (fanPairing_adj G hG z a a').mp haa'
  have hx : ¬ G.Adj x.val a'.val := by
    rw [← hm]
    exact fiberVertex_not_adj_mate G z hG a b
  have ha : a.val ∈ commons G x.val a'.val :=
    (mem_commons G).mpr ⟨fiberVertex_adj_first G z hG a b, haa'.symm⟩
  let S := (commons G x.val a'.val).erase a.val
  have hCard : S.card = 1 := by
    change ((commons G x.val a'.val).erase a.val).card = 1
    rw [Finset.card_erase_of_mem ha, commons_card, hG.of_not_adj (fan_ne_outer G z a' x).symm hx]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hCard
  have hyMem : y ∈ S := by rw [hy]; simp
  obtain ⟨hyne, hyc⟩ := Finset.mem_erase.mp hyMem
  have hyAdj := (mem_commons G).mp hyc
  have hyz : z ≠ y := fun he => ((mem_exterior G).mp x.property).2 (he.symm ▸ hyAdj.1.symm)
  have hzNo : ¬ G.Adj z y := by
    intro hzy
    let yf : Fan G z := ⟨y, (SimpleGraph.mem_neighborFinset G z _).mpr hzy⟩
    have hyf : mate G z hG a' = yf := (fanPairing_adj G hG z a' yf).mp hyAdj.2
    have hA : mate G z hG a' = a := (fanPairing_adj G hG z a' a).mp haa'.symm
    exact hyne (congrArg Subtype.val (hyf.symm.trans hA))
  let w : Outer G z := ⟨y, (mem_exterior G).mpr ⟨hyz, hzNo⟩⟩
  obtain ⟨c, hc⟩ := exists_fiberVertex_of_adj G z hG a' w hyAdj.2.symm
  refine ⟨c, ?_, ?_⟩
  · change G.Adj x.val (fiberVertex G z hG a' c).val
    rw [hc]
    exact hyAdj.1
  · intro d hd
    let t := fiberVertex G z hG a' d
    have hIn : t.val ∈ S := Finset.mem_erase.mpr
      ⟨(fan_ne_outer G z a t).symm, (mem_commons G).mpr
        ⟨hd, (fiberVertex_adj_first G z hG a' d).symm⟩⟩
    rw [hy, Finset.mem_singleton] at hIn
    apply fiberVertex_injective G z hG a'
    exact (show t = w from Subtype.ext hIn).trans hc.symm

/-- Adjacent fan vertices have a perfect matching between their exterior fibers. -/
def mateFiberMatching (a a' : Fan G z) (haa' : G.Adj a.val a'.val) :
    FiberLabels G z hG a ≃ FiberLabels G z hG a' where
  toFun b := (existsUnique_partner_across_mates G z hG a a' haa' b).choose
  invFun c := (existsUnique_partner_across_mates G z hG a' a haa'.symm c).choose
  left_inv b := by
    let c := (existsUnique_partner_across_mates G z hG a a' haa' b).choose
    have hc := (existsUnique_partner_across_mates G z hG a a' haa' b).choose_spec.1
    exact ((existsUnique_partner_across_mates G z hG a' a haa'.symm c).choose_spec.2 _ hc.symm).symm
  right_inv c := by
    let b := (existsUnique_partner_across_mates G z hG a' a haa'.symm c).choose
    have hb := (existsUnique_partner_across_mates G z hG a' a haa'.symm c).choose_spec.1
    exact ((existsUnique_partner_across_mates G z hG a a' haa' b).choose_spec.2 _ hb.symm).symm

theorem mateFiberMatching_eq_iff_adj (a a' : Fan G z) (haa' : G.Adj a.val a'.val)
    (b : FiberLabels G z hG a) (c : FiberLabels G z hG a') :
    mateFiberMatching G z hG a a' haa' b = c ↔
      G.Adj (fiberVertex G z hG a b).val (fiberVertex G z hG a' c).val := by
  have hs := (existsUnique_partner_across_mates G z hG a a' haa' b).choose_spec
  exact ⟨fun he => he ▸ hs.1, fun ha => (hs.2 c ha).symm⟩

/-- Identify the second labels in the two fibers of a fan pair. -/
def mateLabelEquiv (a : Fan G z) : FiberLabels G z hG a ≃ FiberLabels G z hG (mate G z hG a) where
  toFun b := ⟨b.val, fun h => b.property (h.trans (fanGroup_mate G z hG a))⟩
  invFun b := ⟨b.val, fun h => b.property (h.trans (fanGroup_mate G z hG a).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The matching of the opposite fibers, viewed as a permutation of their
common set of second labels. -/
def mateFiberPermutation (a : Fan G z) : Equiv.Perm (FiberLabels G z hG a) :=
  (mateFiberMatching G z hG a (mate G z hG a)
    ((fanPairing_adj G hG z _ _).mpr rfl)).trans (mateLabelEquiv G z hG a).symm

theorem mateFiberPermutation_eq_iff_adj (a : Fan G z) (b c : FiberLabels G z hG a) :
    mateFiberPermutation G z hG a b = c ↔
      G.Adj (fiberVertex G z hG a b).val
        (fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a c)).val := by
  let h : G.Adj a.val (mate G z hG a).val := (fanPairing_adj G hG z _ _).mpr rfl
  change (mateLabelEquiv G z hG a).symm (mateFiberMatching G z hG a (mate G z hG a) h b) = c ↔ _
  rw [Equiv.symm_apply_eq]
  exact mateFiberMatching_eq_iff_adj G z hG a (mate G z hG a) h b (mateLabelEquiv G z hG a c)

private theorem fiberVertex_mate_swap (a : Fan G z) (b : FiberLabels G z hG a) :
    fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a b) =
      fiberVertex G z hG b.val ((expectedFiberPairing G z hG b.val).partner (swapLabel G z hG a b)) := by
  apply labelsAt_injective G z hG
  change labelsAt G z (fiberVertex G z hG (mate G z hG a) (mateLabelEquiv G z hG a b)).val =
    labelsAt G z (fiberVertex G z hG b.val ((expectedFiberPairing G z hG b.val).partner
      (swapLabel G z hG a b))).val
  rw [labelsAt_fiberVertex, labelsAt_fiberVertex]
  exact Finset.pair_comm _ _

/-- A moved second label means precisely that the predicted edge through
that second label is absent. -/
theorem mateFiberPermutation_moved_iff (a : Fan G z) (b : FiberLabels G z hG a) :
    mateFiberPermutation G z hG a b ≠ b ↔
      ¬ G.Adj (fiberVertex G z hG b.val (swapLabel G z hG a b)).val
        (fiberVertex G z hG b.val ((expectedFiberPairing G z hG b.val).partner
          (swapLabel G z hG a b))).val := by
  rw [ne_eq, mateFiberPermutation_eq_iff_adj G z hG a b b,
    fiberVertex_swap G z hG a b, fiberVertex_mate_swap G z hG a b]

private theorem fiberVertex_ne_across_mates (a : Fan G z)
    (b : FiberLabels G z hG a) (d : FiberLabels G z hG (mate G z hG a)) :
    (fiberVertex G z hG a b).val ≠ (fiberVertex G z hG (mate G z hG a) d).val := by
  intro he
  apply fiberVertex_not_adj_mate G z hG a b
  rw [he]
  exact fiberVertex_adj_first G z hG (mate G z hG a) d

/-- If the two fibers of a fan pair both follow the expected matching,
the matching between them cannot transpose the two labels of another fan pair. -/
private theorem no_mate_transposition (a : Fan G z) (b : FiberLabels G z hG a)
    (ha : ¬ BadFiber G z hG a) (ha' : ¬ BadFiber G z hG (mate G z hG a))
    (h₁ : mateFiberPermutation G z hG a b = (expectedFiberPairing G z hG a).partner b)
    (h₂ : mateFiberPermutation G z hG a ((expectedFiberPairing G z hG a).partner b) = b) :
    False := by
  let c := (expectedFiberPairing G z hG a).partner b
  let e := mateLabelEquiv G z hG a
  let x := fiberVertex G z hG a b
  let y := fiberVertex G z hG (mate G z hG a) (e b)
  let u := fiberVertex G z hG a c
  let v := fiberVertex G z hG (mate G z hG a) (e c)
  have hxy : x.val ≠ y.val := fiberVertex_ne_across_mates G z hG a b (e b)
  have hnot : ¬ G.Adj x.val y.val := fun h =>
    (expectedFiberPairing G z hG a).ne_self b
      (h₁.symm.trans ((mateFiberPermutation_eq_iff_adj G z hG a b b).mpr h))
  have hb : b.val.val ∈ commons G x.val y.val := (mem_commons G).mpr
    ⟨fiberVertex_adj_second G z hG a b, fiberVertex_adj_second G z hG (mate G z hG a) (e b)⟩
  have hu : u.val ∈ commons G x.val y.val := (mem_commons G).mpr
    ⟨good_fiber_adj G z hG ha b, ((mateFiberPermutation_eq_iff_adj G z hG a c b).mp h₂).symm⟩
  have hv : v.val ∈ commons G x.val y.val := (mem_commons G).mpr
    ⟨(mateFiberPermutation_eq_iff_adj G z hG a b c).mp h₁,
      good_fiber_adj G z hG ha' (e b)⟩
  have hSubset : ({b.val.val, u.val, v.val} : Finset V) ⊆ commons G x.val y.val := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb, hu, hv⟩
  have hCard : ({b.val.val, u.val, v.val} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, fan_ne_outer G z b.val u, fan_ne_outer G z b.val v,
      fiberVertex_ne_across_mates G z hG a c (e c), rfl⟩
  have hLe := Finset.card_le_card hSubset
  rw [hCard, commons_card, hG.of_not_adj hxy hnot] at hLe
  omega

private theorem bad_fiber_of_moved (a : Fan G z) (b : FiberLabels G z hG a)
    (h : mateFiberPermutation G z hG a b ≠ b) : BadFiber G z hG b.val :=
  ⟨swapLabel G z hG a b, (mateFiberPermutation_moved_iff G z hG a b).mp h⟩

/-- Every defective fiber is accompanied by a defective fiber belonging to
a different pair in the root neighborhood. -/
theorem exists_bad_fiber_different_group (b : Fan G z) (hb : BadFiber G z hG b) :
    ∃ d : Fan G z, BadFiber G z hG d ∧ fanGroup G z hG d ≠ fanGroup G z hG b := by
  by_contra hNo
  have hAll (d : Fan G z) (hd : BadFiber G z hG d) : fanGroup G z hG d = fanGroup G z hG b := by
    by_contra hne
    exact hNo ⟨d, hd, hne⟩
  obtain ⟨s, hs⟩ := hb
  let a := s.val
  let t := swapLabel G z hG b s
  let p := mateFiberPermutation G z hG a
  let q := expectedFiberPairing G z hG a
  have htm : p t ≠ t := (mateFiberPermutation_moved_iff G z hG a t).mpr hs
  have hImage {v : FiberLabels G z hG a} (hv : p v ≠ v) : p (p v) ≠ p v :=
    fun he => hv (p.injective he)
  have hLabels (v : FiberLabels G z hG a) (hv : p v ≠ v) : v = t ∨ v = q.partner t := by
    have hg := hAll v.val (bad_fiber_of_moved G z hG a v hv)
    rcases eq_or_mate_of_fanGroup_eq G z hG hg.symm with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)
  have h₁ : p t = q.partner t := (hLabels (p t) (hImage htm)).resolve_left htm
  have hcm : p (q.partner t) ≠ q.partner t := h₁ ▸ hImage htm
  have h₂ : p (q.partner t) = t := (hLabels (p (q.partner t)) (hImage hcm)).resolve_right hcm
  have ha : ¬ BadFiber G z hG a := fun hd => s.property (hAll a hd)
  have ha' : ¬ BadFiber G z hG (mate G z hG a) := fun hd =>
    s.property ((fanGroup_mate G z hG a).symm.trans (hAll _ hd))
  exact no_mate_transposition G z hG a t ha ha' h₁ h₂

theorem exists_bad_fibers_different_groups :
    ∃ a b : Fan G z, BadFiber G z hG a ∧ BadFiber G z hG b ∧
      fanGroup G z hG a ≠ fanGroup G z hG b := by
  obtain ⟨a, ha⟩ := exists_bad_fiber G z hG
  obtain ⟨b, hb, hne⟩ := exists_bad_fiber_different_group G z hG a ha
  exact ⟨a, b, ha, hb, hne.symm⟩

/-- At every root, at least four expected pairs are absent across the fibers. -/
theorem four_le_total_missing_fiber_pairs :
    4 ≤ ∑ a : Fan G z, (missingPairs (actualFiberPairing G z hG a)
      (expectedFiberPairing G z hG a)).card := by
  obtain ⟨a, b, ha, hb, hGroup⟩ := exists_bad_fibers_different_groups G z hG
  have hab : a ≠ b := fun he => hGroup (congrArg (fanGroup G z hG) he)
  let f (d : Fan G z) := (missingPairs (actualFiberPairing G z hG d)
    (expectedFiberPairing G z hG d)).card
  have hLe : (∑ d ∈ ({a, b} : Finset (Fan G z)), f d) ≤ ∑ d : Fan G z, f d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hab] at hLe
  have hA : 2 ≤ f a := two_le_missing_pairs_of_bad_fiber G z hG ha
  have hB : 2 ≤ f b := two_le_missing_pairs_of_bad_fiber G z hG hb
  change 4 ≤ ∑ d : Fan G z, f d
  omega

end

end FloodAsymmetryFiberDefects
end

section

/-!
# Present fiber pairs and triangular prisms

At a root, each expected fiber pair is indexed by a fan vertex and
one of the six other fan groups. The present pairs correspond to
prisms containing the root. Counting the same incidences by prisms
relates the total number of missing pairs to the number of prisms.
-/

namespace FloodAsymmetryPrismCount

open Finset FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryRootCount
open FloodAsymmetryRootFrame FloodAsymmetryFiberCover FloodAsymmetryFiberDefects
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

/-- The two triangles of a prism. In the strongly regular graph,
the cross edges form a matching by uniqueness of adjacent common neighbors. -/
structure IsPrismPair (G : SimpleGraph V) (T U : Finset V) : Prop where
  leftTriangle : G.IsNClique 3 T
  rightTriangle : G.IsNClique 3 U
  disjoint : Disjoint T U
  matchesLeft : ∀ a ∈ T, ∃ b ∈ U, G.Adj a b
  matchesRight : ∀ b ∈ U, ∃ a ∈ T, G.Adj a b

omit [Fintype V] [DecidableEq V] in
theorem IsPrismPair.symm {G : SimpleGraph V} {T U : Finset V}
    (h : IsPrismPair G T U) : IsPrismPair G U T :=
  ⟨h.rightTriangle, h.leftTriangle, h.disjoint.symm,
    fun b hb => let ⟨a, ha, hab⟩ := h.matchesRight b hb; ⟨a, ha, hab.symm⟩,
    fun a ha => let ⟨b, hb, hab⟩ := h.matchesLeft a ha; ⟨b, hb, hab.symm⟩⟩

/-- An unordered triangle in the actual graph. -/
abbrev Triangle (G : SimpleGraph V) := {T : Finset V // G.IsNClique 3 T}

instance triangleFintype (G : SimpleGraph V) : Fintype (Triangle G) := Fintype.ofFinite _

/-- A prism is indexed by its unordered pair of triangular sides. -/
abbrev Prism (G : SimpleGraph V) :=
  {S : Finset (Finset V) // ∃ T U, IsPrismPair G T U ∧ S = {T, U}}

def prismVertices {G : SimpleGraph V} (P : Prism G) : Finset V :=
  P.val.biUnion id

omit [Fintype V] in
theorem prismVertices_eq_union {G : SimpleGraph V} {P : Prism G} {T U : Finset V}
    (h : P.val = {T, U}) : prismVertices P = T ∪ U := by
  rw [prismVertices, h]
  ext v
  simp

omit [Fintype V] in
theorem card_prismVertices {G : SimpleGraph V} (P : Prism G) :
    (prismVertices P).card = 6 := by
  obtain ⟨T, U, h, hP⟩ := P.property
  rw [prismVertices_eq_union hP, Finset.card_union_of_disjoint h.disjoint,
    h.leftTriangle.card_eq, h.rightTriangle.card_eq]

abbrev PrismsAt (G : SimpleGraph V) (z : V) := {P : Prism G // z ∈ prismVertices P}

/-- An edge between the two triangular sides of a prism. -/
def PrismCrosses {G : SimpleGraph V} (P : Prism G) (v w : V) : Prop :=
  G.Adj v w ∧ ∃ T U, IsPrismPair G T U ∧ P.val = {T, U} ∧ v ∈ T ∧ w ∈ U

abbrev EdgePrisms (G : SimpleGraph V) (v w : V) := {P : Prism G // PrismCrosses P v w}

omit [Fintype V] in
private theorem PrismCrosses.symm {G : SimpleGraph V} {P : Prism G} {v w : V}
    (h : PrismCrosses P v w) : PrismCrosses P w v := by
  obtain ⟨hvw, T, U, hP, hCode, hv, hw⟩ := h
  exact ⟨hvw.symm, U, T, hP.symm, hCode.trans (Finset.pair_comm T U), hw, hv⟩

omit [Fintype V] in
private theorem prismAt_sides {G : SimpleGraph V} {z : V} (P : PrismsAt G z) :
    ∃ T U, IsPrismPair G T U ∧ z ∈ T ∧ P.val.val = {T, U} := by
  obtain ⟨T, U, h, hP⟩ := P.val.property
  have hz := P.property
  rw [prismVertices_eq_union hP, Finset.mem_union] at hz
  rcases hz with hz | hz
  · exact ⟨T, U, h, hz, hP⟩
  · exact ⟨U, T, h.symm, hz, hP.trans (Finset.pair_comm T U)⟩

omit [Fintype V] in
theorem triangle_of_three_edges {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsNClique 3 ({a, b, c} : Finset V) := by
  refine ⟨?_, Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩⟩
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_insert,
    SimpleGraph.isClique_pair]
  refine ⟨fun _ => hbc, ?_⟩
  intro v hv _
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact hab
  · obtain rfl := Set.mem_singleton_iff.mp hv
    exact hac

theorem triangle_external_neighbor_unique (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) {T : Finset V} (hT : G.IsNClique 3 T)
    {x a b : V} (hx : x ∉ T) (ha : a ∈ T) (hb : b ∈ T)
    (hxa : G.Adj x a) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  have hlt : ({a, b} : Finset V).card < T.card := by
    rw [Finset.card_pair hab, hT.card_eq]
    decide
  obtain ⟨c, hc, hpair⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hac : a ≠ c := fun e => hpair (by simp [e])
  have hbc : b ≠ c := fun e => hpair (by simp [e])
  exact triangle_external_at_most_one G hG
    (hT.isClique ha hb hab) (hT.isClique ha hc hac) (hT.isClique hb hc hbc)
    (show x ≠ c from fun e => hx (by rwa [e])) hxa hxb

private theorem triangle_eq_one_prism_side (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2)
    {T U S : Finset V} (h : IsPrismPair G T U) (hS : G.IsNClique 3 S)
    (hSub : S ⊆ T ∪ U) : S = T ∨ S = U := by
  by_cases hT : S ⊆ T
  · exact Or.inl (Finset.eq_of_subset_of_card_le hT (by rw [hS.card_eq, h.leftTriangle.card_eq]))
  by_cases hU : S ⊆ U
  · exact Or.inr (Finset.eq_of_subset_of_card_le hU (by rw [hS.card_eq, h.rightTriangle.card_eq]))
  exfalso
  obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp hT
  obtain ⟨y, hy, hyU⟩ := Finset.not_subset.mp hU
  have hxU := (Finset.mem_union.mp (hSub hx)).resolve_left hxT
  have hyT := (Finset.mem_union.mp (hSub hy)).resolve_right hyU
  have hxy : x ≠ y := fun e => hxT (e.symm ▸ hyT)
  have hLt : ({x, y} : Finset V).card < S.card := by
    rw [Finset.card_pair hxy, hS.card_eq]
    decide
  obtain ⟨w, hw, hNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hLt
  have hxw : x ≠ w := fun e => hNot (by simp [e])
  have hyw : y ≠ w := fun e => hNot (by simp [e])
  rcases Finset.mem_union.mp (hSub hw) with hwT | hwU
  · exact hyw (triangle_external_neighbor_unique G hG h.leftTriangle hxT hyT hwT
      (hS.isClique hx hy hxy) (hS.isClique hx hw hxw))
  · exact hxw (triangle_external_neighbor_unique G hG h.rightTriangle hyU hxU hwU
      (hS.isClique hy hx hxy.symm) (hS.isClique hy hw hyw))

/-- The vertices of an induced prism determine its two triangular sides. -/
theorem prismVertices_injective (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) :
    Function.Injective (prismVertices (G := G)) := by
  intro P Q he
  obtain ⟨T, U, hP, hCode⟩ := P.property
  obtain ⟨T', U', hQ, hCode'⟩ := Q.property
  rw [prismVertices_eq_union hCode, prismVertices_eq_union hCode'] at he
  have hT' := triangle_eq_one_prism_side G hG hP hQ.leftTriangle (by
    rw [he]
    exact Finset.subset_union_left)
  have hU' := triangle_eq_one_prism_side G hG hP hQ.rightTriangle (by
    rw [he]
    exact Finset.subset_union_right)
  have hne : T' ≠ U' := by
    intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T'.card by rw [hQ.leftTriangle.card_eq]; decide)
    exact Finset.disjoint_left.mp hQ.disjoint hx (h ▸ hx)
  apply Subtype.ext
  rw [hCode, hCode']
  rcases hT' with hT' | hT' <;> rcases hU' with hU' | hU'
  · exact (hne (hT'.trans hU'.symm)).elim
  · rw [hT', hU']
  · rw [hT', hU', Finset.pair_comm T U]
  · exact (hne (hT'.trans hU'.symm)).elim

section Root

variable (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)

private abbrev coords := fanCoords G hG z

/-- The expected pairs in a fiber are indexed by the other fan groups. -/
abbrev PairChoice (b : Fan G z) := {g : Fin 7 // g ≠ fanGroup G z hG b}

private def choiceLabel (b : Fan G z) (g : PairChoice G z hG b) (s : Bool) :
    FiberLabels G z hG b :=
  ⟨coords G z hG (g.val, s), by simpa only [fanGroup_coords] using g.property⟩

private theorem choiceLabel_flip (b : Fan G z) (g : PairChoice G z hG b) (s : Bool) :
    (expectedFiberPairing G z hG b).partner (choiceLabel G z hG b g s) =
      choiceLabel G z hG b g (!s) :=
  Subtype.ext (fanCoords_partner G hG z g.val s)

private theorem exists_choiceLabel (b : Fan G z) (a : FiberLabels G z hG b) :
    ∃ (g : PairChoice G z hG b) (s : Bool), a = choiceLabel G z hG b g s := by
  obtain ⟨⟨i, s⟩, hi⟩ := (coords G z hG).surjective a.val
  have hg : i ≠ fanGroup G z hG b := by
    rw [← fanGroup_coords G z hG i s, hi]
    exact a.property
  exact ⟨⟨i, hg⟩, s, Subtype.ext hi.symm⟩

private def choicePair (b : Fan G z) (g : PairChoice G z hG b) :
    Finset (FiberLabels G z hG b) :=
  {choiceLabel G z hG b g false, choiceLabel G z hG b g true}

private theorem choicePair_injective (b : Fan G z) : Function.Injective (choicePair G z hG b) := by
  intro g i he
  have hMem : choiceLabel G z hG b g false ∈ choicePair G z hG b i := by
    rw [← he]
    simp [choicePair]
  simp only [choicePair, Finset.mem_insert, Finset.mem_singleton] at hMem
  apply Subtype.ext
  rcases hMem with he | he <;>
    simpa only [choiceLabel, fanGroup_coords] using congrArg (fun l : FiberLabels G z hG b =>
      fanGroup G z hG l.val) he

/-- A present choice is an expected pair whose two exterior endpoints are adjacent. -/
def Present (b : Fan G z) (g : PairChoice G z hG b) : Prop :=
  G.Adj (fiberVertex G z hG b (choiceLabel G z hG b g false)).val
    (fiberVertex G z hG b (choiceLabel G z hG b g true)).val

local instance (b : Fan G z) (g : PairChoice G z hG b) :
    Decidable (Present G z hG b g) := Classical.propDecidable _

private abbrev PresentChoices := Σ b : Fan G z, {g : PairChoice G z hG b // Present G z hG b g}

private theorem partner_eq_iff_present (b : Fan G z) (g : PairChoice G z hG b) (s : Bool) :
    (actualFiberPairing G z hG b).partner (choiceLabel G z hG b g s) =
      (expectedFiberPairing G z hG b).partner (choiceLabel G z hG b g s) ↔ Present G z hG b g := by
  rw [choiceLabel_flip, actualFiberPairing_eq_iff_adj]
  cases s
  · rfl
  · exact G.symm.iff _ _

private theorem missingPairs_eq_image (b : Fan G z) :
    missingPairs (actualFiberPairing G z hG b) (expectedFiberPairing G z hG b) =
      (Finset.univ.filter (fun g : PairChoice G z hG b => ¬ Present G z hG b g)).image
        (choicePair G z hG b) := by
  ext S
  simp only [missingPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨g, s, rfl⟩ := exists_choiceLabel G z hG b a
    refine ⟨g, fun hp => ha ((partner_eq_iff_present G z hG b g s).mpr hp), ?_⟩
    rw [choiceLabel_flip]
    cases s
    · rfl
    · exact Finset.pair_comm _ _
  · rintro ⟨g, hg, rfl⟩
    refine ⟨choiceLabel G z hG b g false,
      fun he => hg ((partner_eq_iff_present G z hG b g false).mp he), ?_⟩
    rw [choiceLabel_flip]
    rfl

/-- The number of missing expected pairs in a single fiber. -/
def fiberDefectCount (b : Fan G z) : ℕ :=
  (missingPairs (actualFiberPairing G z hG b) (expectedFiberPairing G z hG b)).card

/-- The total number of missing expected pairs across the fibers of a root. -/
def defectCount : ℕ :=
  ∑ b : Fan G z, fiberDefectCount G z hG b

private theorem card_present_add_missing (b : Fan G z) :
    Fintype.card {g : PairChoice G z hG b // Present G z hG b g} +
      fiberDefectCount G z hG b = 6 := by
  have hCount : Fintype.card (PairChoice G z hG b) = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [fiberDefectCount, missingPairs_eq_image, Finset.card_image_of_injective _ (choicePair_injective G z hG b),
    Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ, hCount]

private theorem defectCount_add_card_present :
    defectCount G z hG + Fintype.card (PresentChoices G z hG) = 84 := by
  rw [add_comm, defectCount, Fintype.card_sigma, ← Finset.sum_add_distrib]
  norm_num [card_present_add_missing, hG.regular z]

private def rootTriangle (g : Fin 7) : Finset V :=
  {z, (coords G z hG (g, false)).val, (coords G z hG (g, true)).val}

private theorem rootTriangle_isTriangle (g : Fin 7) :
    G.IsNClique 3 (rootTriangle G z hG g) :=
  triangle_of_three_edges (fan_adj G _) (fan_adj G _)
    ((fanPairing_adj G hG z _ _).mpr (fanCoords_partner G hG z g false))

private theorem fan_mem_rootTriangle_iff (b : Fan G z) (g : Fin 7) :
    b.val ∈ rootTriangle G z hG g ↔ fanGroup G z hG b = g := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (coords G z hG).surjective b
  have hz := (fan_adj G (coords G z hG (i, s))).ne.symm
  rw [fanGroup_coords]
  simp only [rootTriangle, Finset.mem_insert, Finset.mem_singleton, hz, false_or]
  have hCoords (t : Bool) :
      (coords G z hG (i, s)).val = (coords G z hG (g, t)).val ↔ i = g ∧ s = t := by
    constructor
    · intro he
      have h := (coords G z hG).injective (Subtype.ext he)
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hCoords, hCoords, ← and_or_left]
  simp

private theorem rootTriangle_injective : Function.Injective (rootTriangle G z hG) := by
  intro g i h
  have hm : (coords G z hG (g, false)).val ∈ rootTriangle G z hG i := by
    rw [← h]
    simp [rootTriangle]
  simpa only [fan_mem_rootTriangle_iff, fanGroup_coords] using hm

private theorem outer_notMem_rootTriangle (g : Fin 7) (x : Outer G z) :
    x.val ∉ rootTriangle G z hG g := by
  intro hx
  obtain ⟨hne, hna⟩ := (mem_exterior G).mp x.property
  simp only [rootTriangle, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with he | he | he
  · exact hne he.symm
  · exact hna (he.symm ▸ fan_adj G (coords G z hG (g, false)))
  · exact hna (he.symm ▸ fan_adj G (coords G z hG (g, true)))

private abbrev choiceExterior (b : Fan G z) (g : PairChoice G z hG b) (s : Bool) :=
  fiberVertex G z hG b (choiceLabel G z hG b g s)

private def oppositeTriangle (b : Fan G z) (g : PairChoice G z hG b) : Finset V :=
  {b.val, (choiceExterior G z hG b g false).val, (choiceExterior G z hG b g true).val}

private theorem oppositeTriangle_isTriangle (b : Fan G z) (g : PairChoice G z hG b)
    (hp : Present G z hG b g) : G.IsNClique 3 (oppositeTriangle G z hG b g) :=
  triangle_of_three_edges (fiberVertex_adj_first G z hG b _).symm
    (fiberVertex_adj_first G z hG b _).symm hp

private theorem prismPair_of_present (b : Fan G z) (g : PairChoice G z hG b)
    (hp : Present G z hG b g) :
    IsPrismPair G (rootTriangle G z hG g.val) (oppositeTriangle G z hG b g) := by
  refine ⟨rootTriangle_isTriangle G z hG g.val, oppositeTriangle_isTriangle G z hG b g hp,
    Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v hL hR
    simp only [oppositeTriangle, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl
    · exact g.property ((fan_mem_rootTriangle_iff G z hG b g.val).mp hL).symm
    · exact outer_notMem_rootTriangle G z hG g.val _ hL
    · exact outer_notMem_rootTriangle G z hG g.val _ hL
  · intro v hv
    simp only [rootTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨b.val, by simp [oppositeTriangle], fan_adj G b⟩
    · exact ⟨(choiceExterior G z hG b g false).val, by simp [oppositeTriangle],
        (fiberVertex_adj_second G z hG b (choiceLabel G z hG b g false)).symm⟩
    · exact ⟨(choiceExterior G z hG b g true).val, by simp [oppositeTriangle],
        (fiberVertex_adj_second G z hG b (choiceLabel G z hG b g true)).symm⟩
  · intro v hv
    simp only [oppositeTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨z, by simp [rootTriangle], fan_adj G b⟩
    · exact ⟨(coords G z hG (g.val, false)).val, by simp [rootTriangle],
        (fiberVertex_adj_second G z hG b (choiceLabel G z hG b g false)).symm⟩
    · exact ⟨(coords G z hG (g.val, true)).val, by simp [rootTriangle],
        (fiberVertex_adj_second G z hG b (choiceLabel G z hG b g true)).symm⟩

private def prismOfPresent (p : PresentChoices G z hG) : PrismsAt G z := by
  let T := rootTriangle G z hG p.2.val.val
  let U := oppositeTriangle G z hG p.1 p.2.val
  refine ⟨⟨{T, U}, T, U, prismPair_of_present G z hG p.1 p.2.val p.2.property, rfl⟩, ?_⟩
  rw [prismVertices_eq_union (T := T) (U := U) rfl]
  exact Finset.mem_union_left U (by simp [T, rootTriangle])

omit [Fintype V] in
/-- The side containing the root resolves the two orders of the same sides. -/
private theorem eq_prism_sides {z : V} {T U T' U' : Finset V}
    (he : ({T, U} : Finset (Finset V)) = {T', U'})
    (hzT : z ∈ T) (hzT' : z ∈ T') (hD : Disjoint T U) (hD' : Disjoint T' U') :
    T = T' ∧ U = U' := by
  have hT : T ∈ ({T', U'} : Finset (Finset V)) := by rw [← he]; simp
  have hU : U ∈ ({T', U'} : Finset (Finset V)) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT hU
  refine ⟨hT.resolve_right ?_, hU.resolve_left ?_⟩
  · intro h
    exact Finset.disjoint_left.mp hD' hzT' (h ▸ hzT)
  · intro h
    exact Finset.disjoint_left.mp hD hzT (h.symm ▸ hzT')

private theorem prismOfPresent_injective : Function.Injective (prismOfPresent G z hG) := by
  rintro ⟨b, g, hp⟩ ⟨d, i, hq⟩ h
  have he := congrArg (fun P : PrismsAt G z => P.val.val) h
  change ({rootTriangle G z hG g.val, oppositeTriangle G z hG b g} : Finset (Finset V)) =
    {rootTriangle G z hG i.val, oppositeTriangle G z hG d i} at he
  have hP := prismPair_of_present G z hG b g hp
  have hQ := prismPair_of_present G z hG d i hq
  obtain ⟨hT, hU⟩ := eq_prism_sides (z := z) he
    (by simp [rootTriangle]) (by simp [rootTriangle]) hP.disjoint hQ.disjoint
  have hgi := rootTriangle_injective G z hG hT
  have hNot : z ∉ oppositeTriangle G z hG b g :=
    fun hzU => Finset.disjoint_left.mp hP.disjoint (by simp [rootTriangle]) hzU
  have hdU : d.val ∈ oppositeTriangle G z hG b g := by rw [hU]; simp [oppositeTriangle]
  have hbd : b = d := Subtype.ext
    (triangle_external_neighbor_unique G hG hP.rightTriangle hNot
      (by simp [oppositeTriangle]) hdU (fan_adj G b) (fan_adj G d))
  subst d
  have hgi' : g = i := Subtype.ext hgi
  subst i
  rfl

private theorem exists_rootGroup_of_triangle {T : Finset V}
    (hT : G.IsNClique 3 T) (hz : z ∈ T) : ∃ g, T = rootTriangle G z hG g := by
  have hCard : (T.erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hz, hT.card_eq]
  obtain ⟨a, a', hne, hErase⟩ := Finset.card_eq_two.mp hCard
  have hA : a ∈ T.erase z := by rw [hErase]; simp
  have hA' : a' ∈ T.erase z := by rw [hErase]; simp
  obtain ⟨haz, ha⟩ := Finset.mem_erase.mp hA
  obtain ⟨ha'z, ha'⟩ := Finset.mem_erase.mp hA'
  let u : Fan G z := ⟨a, (SimpleGraph.mem_neighborFinset G z a).mpr
    (hT.isClique hz ha haz.symm)⟩
  let v : Fan G z := ⟨a', (SimpleGraph.mem_neighborFinset G z a').mpr
    (hT.isClique hz ha' ha'z.symm)⟩
  have hMate : (fanPairing G hG z).partner u = v :=
    (fanPairing_adj G hG z u v).mp (hT.isClique ha ha' hne)
  obtain ⟨⟨i, s⟩, hi⟩ := (coords G z hG).surjective u
  have haEq : (coords G z hG (i, s)).val = a := congrArg Subtype.val hi
  have ha'Eq : (coords G z hG (i, !s)).val = a' := congrArg Subtype.val
    ((fanCoords_partner G hG z i s).symm.trans
      ((congrArg (fanPairing G hG z).partner hi).trans hMate))
  have hTriple : T = {z, a, a'} := by
    simpa only [hErase] using (Finset.insert_erase hz).symm
  refine ⟨i, ?_⟩
  rw [hTriple, ← haEq, ← ha'Eq]
  cases s
  · rfl
  · exact congrArg (insert z) (Finset.pair_comm _ _)

/-- The seven pairs of the fan index the actual triangles through the root. -/
def trianglesThroughEquiv : Fin 7 ≃ {T : Triangle G // z ∈ T.val} := by
  let f (g : Fin 7) : {T : Triangle G // z ∈ T.val} :=
    ⟨⟨rootTriangle G z hG g, rootTriangle_isTriangle G z hG g⟩, by simp [rootTriangle]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g i h
    exact rootTriangle_injective G z hG
      (congrArg (fun t : {T : Triangle G // z ∈ T.val} => t.val.val) h)
  · rintro ⟨T, hz⟩
    obtain ⟨g, hg⟩ := exists_rootGroup_of_triangle G z hG T.property hz
    exact ⟨g, Subtype.ext (Subtype.ext hg.symm)⟩

private theorem choiceExterior_ne (b : Fan G z) (g : PairChoice G z hG b) :
    (choiceExterior G z hG b g false).val ≠ (choiceExterior G z hG b g true).val := by
  intro h
  have hl := fiberVertex_injective G z hG b (Subtype.ext h)
  have h' := (coords G z hG).injective (congrArg Subtype.val hl)
  exact Bool.false_ne_true (congrArg Prod.snd h')

private theorem fiberVertex_eq_of_two_neighbors (b : Fan G z) (a : FiberLabels G z hG b)
    (x : Outer G z) (hxb : G.Adj x.val b.val) (hxa : G.Adj x.val a.val.val) :
    fiberVertex G z hG b a = x := by
  obtain ⟨c, hc⟩ := exists_fiberVertex_of_adj G z hG b x hxb
  have ha := (mem_labelsAt G z x.val a.val).mpr hxa
  rw [← hc, labelsAt_fiberVertex, Finset.mem_insert, Finset.mem_singleton] at ha
  have hne : a.val ≠ b := fun h => a.property (congrArg (fanGroup G z hG) h)
  exact (congrArg (fiberVertex G z hG b) (Subtype.ext (ha.resolve_left hne))).trans hc

private theorem prismOfPresent_surjective : Function.Surjective (prismOfPresent G z hG) := by
  intro P
  obtain ⟨T, U, hP, hz, hCode⟩ := prismAt_sides P
  obtain ⟨i, rfl⟩ := exists_rootGroup_of_triangle G z hG hP.leftTriangle hz
  obtain ⟨b, hb, hzb⟩ := hP.matchesLeft z hz
  let d : Fan G z := ⟨b, (SimpleGraph.mem_neighborFinset G z b).mpr hzb⟩
  have hzU : z ∉ U := fun h => Finset.disjoint_left.mp hP.disjoint hz h
  have hbT : b ∉ rootTriangle G z hG i :=
    fun h => Finset.disjoint_left.mp hP.disjoint h hb
  let g : PairChoice G z hG d := ⟨i, fun he => hbT
    ((fan_mem_rootTriangle_iff G z hG d i).mpr he.symm)⟩
  have hExt (s : Bool) : (choiceExterior G z hG d g s).val ∈ U := by
    let a := choiceLabel G z hG d g s
    have ha : a.val.val ∈ rootTriangle G z hG i :=
      (fan_mem_rootTriangle_iff G z hG a.val i).mpr (fanGroup_coords G z hG i s)
    obtain ⟨x, hx, hax⟩ := hP.matchesLeft _ ha
    have hxb : x ≠ b := by
      intro he
      have hab : G.Adj a.val.val b := by rwa [← he]
      have hza : z = a.val.val :=
        triangle_external_neighbor_unique G hG hP.leftTriangle hbT hz ha hzb.symm hab.symm
      exact (fan_adj G a.val).ne hza
    have hzx : ¬ G.Adj z x := fun h => hxb
      (triangle_external_neighbor_unique G hG hP.rightTriangle hzU hx hb h hzb)
    let X : Outer G z := ⟨x, (mem_exterior G).mpr ⟨fun h => hzU (by rwa [h]), hzx⟩⟩
    have he : choiceExterior G z hG d g s = X :=
      fiberVertex_eq_of_two_neighbors G z hG d a X (hP.rightTriangle.isClique hx hb hxb) hax.symm
    rw [he]
    exact hx
  have hp : Present G z hG d g :=
    hP.rightTriangle.isClique (hExt false) (hExt true) (choiceExterior_ne G z hG d g)
  have hSub : oppositeTriangle G z hG d g ⊆ U := by
    simp only [oppositeTriangle, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb, hExt false, hExt true⟩
  have hU : oppositeTriangle G z hG d g = U :=
    Finset.eq_of_subset_of_card_le hSub (by
      rw [hP.rightTriangle.card_eq, (oppositeTriangle_isTriangle G z hG d g hp).card_eq])
  refine ⟨⟨d, g, hp⟩, Subtype.ext (Subtype.ext ?_)⟩
  change ({rootTriangle G z hG i, oppositeTriangle G z hG d g} : Finset (Finset V)) = P.val.val
  rw [hCode, hU]

private theorem prismOfPresent_crosses_iff (p : PresentChoices G z hG) (b : Fan G z) :
    PrismCrosses (prismOfPresent G z hG p).val z b.val ↔ p.1 = b := by
  rcases p with ⟨d, g, hp⟩
  let T := rootTriangle G z hG g.val
  let U := oppositeTriangle G z hG d g
  have hP : IsPrismPair G T U := prismPair_of_present G z hG d g hp
  have hz : z ∈ T := by simp [T, rootTriangle]
  have hd : d.val ∈ U := by simp [U, oppositeTriangle]
  constructor
  · rintro ⟨hAdj, T', U', hQ, hCode, hz', hb'⟩
    change ({T, U} : Finset (Finset V)) = {T', U'} at hCode
    obtain ⟨_, hU⟩ := eq_prism_sides hCode hz hz' hP.disjoint hQ.disjoint
    change d = b
    apply Subtype.ext
    exact triangle_external_neighbor_unique G hG hP.rightTriangle
      (fun h => Finset.disjoint_left.mp hP.disjoint hz h)
      hd (hU.symm ▸ hb') (fan_adj G d) hAdj
  · intro h
    change d = b at h
    subst b
    exact ⟨fan_adj G d, T, U, hP, rfl, hz, hd⟩

private def presentChoicesEdgeEquiv (b : Fan G z) :
    {g : PairChoice G z hG b // Present G z hG b g} ≃ EdgePrisms G z b.val := by
  let f (g : {g : PairChoice G z hG b // Present G z hG b g}) : EdgePrisms G z b.val :=
    ⟨(prismOfPresent G z hG ⟨b, g⟩).val,
      (prismOfPresent_crosses_iff G z hG ⟨b, g⟩ b).mpr rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g i he
    have hEq : prismOfPresent G z hG ⟨b, g⟩ = prismOfPresent G z hG ⟨b, i⟩ :=
      Subtype.ext (congrArg (fun p : EdgePrisms G z b.val => p.val) he)
    exact eq_of_heq (Sigma.mk.inj (prismOfPresent_injective G z hG hEq)).2
  · intro P
    obtain ⟨_, T, U, _, hCode, hz, _⟩ := P.property
    have hzP : z ∈ prismVertices P.val := by
      rw [prismVertices_eq_union hCode]
      exact Finset.mem_union_left U hz
    let p : PrismsAt G z := ⟨P.val, hzP⟩
    obtain ⟨⟨d, g⟩, hg⟩ := prismOfPresent_surjective G z hG p
    have hCross : PrismCrosses (prismOfPresent G z hG ⟨d, g⟩).val z b.val := by
      rw [hg]
      exact P.property
    have hd : d = b := (prismOfPresent_crosses_iff G z hG ⟨d, g⟩ b).mp hCross
    subst d
    exact ⟨g, Subtype.ext (congrArg (fun p : PrismsAt G z => p.val) hg)⟩

/-- The present choices in a fiber count prisms crossing its root edge. -/
theorem fiberDefectCount_add_card_edgePrisms (b : Fan G z) :
    fiberDefectCount G z hG b + Nat.card (EdgePrisms G z b.val) = 6 := by
  rw [add_comm, ← Nat.card_congr (presentChoicesEdgeEquiv G z hG b), Nat.card_eq_fintype_card]
  exact card_present_add_missing G z hG b

/-- Each present expected pair gives exactly one prism containing the root. -/
theorem defectCount_add_card_prismsAt :
    defectCount G z hG + Nat.card (PrismsAt G z) = 84 := by
  let e := Equiv.ofBijective (prismOfPresent G z hG)
    ⟨prismOfPresent_injective G z hG, prismOfPresent_surjective G z hG⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact defectCount_add_card_present G z hG

/-- Each present expected pair contributes both of its second labels. -/
theorem card_agreeingFiberLabels_add_twice_defect (b : Fan G z) :
    Nat.card {l : FiberLabels G z hG b // (actualFiberPairing G z hG b).partner l =
      (expectedFiberPairing G z hG b).partner l} + 2 * fiberDefectCount G z hG b = 12 := by
  classical
  let Source := {g : PairChoice G z hG b // Present G z hG b g} × Bool
  let Target := {l : FiberLabels G z hG b // (actualFiberPairing G z hG b).partner l =
    (expectedFiberPairing G z hG b).partner l}
  let f : Source → Target := fun ⟨g, s⟩ =>
    ⟨choiceLabel G z hG b g.val s, (partner_eq_iff_present G z hG b g.val s).mpr g.property⟩
  have hInj : Function.Injective f := by
    rintro ⟨g, s⟩ ⟨k, t⟩ he
    have h := congrArg (fun l : Target => l.val.val) he
    change coords G z hG (g.val.val, s) = coords G z hG (k.val.val, t) at h
    have hp := Prod.mk.inj ((coords G z hG).injective h)
    exact Prod.ext (Subtype.ext (Subtype.ext hp.1)) hp.2
  have hSurj : Function.Surjective f := by
    rintro ⟨l, hl⟩
    obtain ⟨g, s, rfl⟩ := exists_choiceLabel G z hG b l
    exact ⟨⟨⟨g, (partner_eq_iff_present G z hG b g s).mp hl⟩, s⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hInj, hSurj⟩)
  rw [Nat.card_eq_fintype_card] at h
  change Fintype.card Source = Nat.card Target at h
  simp only [Source, Fintype.card_prod, Fintype.card_bool] at h
  have hSum := card_present_add_missing G z hG b
  change Nat.card Target + 2 * fiberDefectCount G z hG b = 12
  omega

end Root

/-- An edge has the same missing-pair count when either endpoint is used as the root. -/
theorem fiberDefectCount_symm (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2)
    {z w : V} (hzw : G.Adj z w) :
    fiberDefectCount G z hG ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr hzw⟩ =
      fiberDefectCount G w hG ⟨z, (SimpleGraph.mem_neighborFinset G w z).mpr hzw.symm⟩ := by
  let e : EdgePrisms G z w ≃ EdgePrisms G w z :=
    ⟨fun p => ⟨p.val, p.property.symm⟩, fun p => ⟨p.val, p.property.symm⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hZ := fiberDefectCount_add_card_edgePrisms G z hG
    ⟨w, (SimpleGraph.mem_neighborFinset G z w).mpr hzw⟩
  have hW := fiberDefectCount_add_card_edgePrisms G w hG
    ⟨z, (SimpleGraph.mem_neighborFinset G w z).mpr hzw.symm⟩
  change _ + Nat.card (EdgePrisms G z w) = 6 at hZ
  change _ + Nat.card (EdgePrisms G w z) = 6 at hW
  rw [Nat.card_congr e] at hZ
  omega

/-- Count the same incidences by vertices and by prisms. -/
theorem sum_card_prismsAt (G : SimpleGraph V) :
    (∑ z : V, Nat.card (PrismsAt G z)) = 6 * Nat.card (Prism G) := by
  classical
  let e : (Σ z : V, PrismsAt G z) ≃ (Σ P : Prism G, ↥(prismVertices P)) :=
    ⟨fun w => ⟨w.2.val, w.1, w.2.property⟩,
      fun w => ⟨w.2.val, w.1, w.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_sigma, Fintype.card_sigma] at h
  calc
    (∑ z : V, Nat.card (PrismsAt G z)) = ∑ z : V, Fintype.card (PrismsAt G z) := by
      simp only [Nat.card_eq_fintype_card]
    _ = ∑ P : Prism G, Fintype.card ↥(prismVertices P) := h
    _ = 6 * Nat.card (Prism G) := by
      simp [Fintype.card_coe, card_prismVertices, Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Across all 99 roots, missing expected pairs and prism incidences partition the choices. -/
theorem sum_defectCount_add_six_mul_card_prisms (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) :
    (∑ z : V, defectCount G z hG) + 6 * Nat.card (Prism G) = 8316 := by
  rw [← sum_card_prismsAt, ← Finset.sum_add_distrib]
  norm_num [defectCount_add_card_prismsAt, hG.card]

/-- A bound of 1151 prisms forces a root with at least 15 missing expected pairs. -/
theorem exists_defectCount_ge_fifteen_of_prism_bound (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) (hPrisms : Nat.card (Prism G) ≤ 1151) :
    ∃ z : V, 15 ≤ defectCount G z hG := by
  by_contra! h
  have hLe : (∑ z : V, defectCount G z hG) ≤ ∑ _ : V, 14 :=
    Finset.sum_le_sum fun z _ => by have hz := h z; omega
  norm_num [hG.card] at hLe
  have hTotal := sum_defectCount_add_six_mul_card_prisms G hG
  omega

/-- The per-root lower bound of four defects gives at most 1320 prisms. -/
theorem card_prisms_le_1320 (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) :
    Nat.card (Prism G) ≤ 1320 := by
  have hLe : (∑ _ : V, 4) ≤ ∑ z : V, defectCount G z hG :=
    Finset.sum_le_sum fun z _ => four_le_total_missing_fiber_pairs G z hG
  norm_num [hG.card] at hLe
  have hTotal := sum_defectCount_add_six_mul_card_prisms G hG
  omega

end

end FloodAsymmetryPrismCount
end
