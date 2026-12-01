/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fintype
import FloodGraphFoundation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Clique

section

/-!
# Projection bounds for finite families of triangle sets

Deleting a coordinate splits a family into two sections. The projections
which see the coordinate distinguish the sections. For other projections
each section has size at most the original projection. An inequality for
products of sums combines the two bounds given by induction.
-/

namespace FloodAsymmetryCover

open Finset
open scoped BigOperators

/-- Combine bounds for the two sections over the same set of projections.
The common factor accounts for projections unaffected by the deleted coordinate. -/
private theorem pow_add_le_mul_prod_add {I : Type*} (s : Finset I) (hs : 0 < s.card)
    (C x y : ℕ) (a b : I → ℕ)
    (hx : x ^ s.card ≤ C * ∏ i ∈ s, a i)
    (hy : y ^ s.card ≤ C * ∏ i ∈ s, b i) :
    (x + y) ^ s.card ≤ C * ∏ i ∈ s, (a i + b i) := by
  let D := C * ∏ i ∈ s, (a i + b i)
  change (x + y) ^ s.card ≤ D
  by_cases hD : D = 0
  · have hX : x ^ s.card ≤ D :=
      hx.trans (Nat.mul_le_mul_left C (Finset.prod_le_prod' fun _ _ => Nat.le_add_right ..))
    have hY : y ^ s.card ≤ D :=
      hy.trans (Nat.mul_le_mul_left C (Finset.prod_le_prod' fun _ _ => Nat.le_add_left ..))
    have hZero (t : ℕ) (ht : t ^ s.card ≤ D) : t = 0 := by
      by_contra hne
      have hPos : 0 < t ^ s.card := pow_pos (Nat.pos_of_ne_zero hne) _
      omega
    simp [hZero x hX, hZero y hY, zero_pow hs.ne']
  have hDP : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hk : 0 < (s.card : ℝ) := by exact_mod_cast hs
  let d (i : I) : ℝ := (a i : ℝ) + b i
  have hd (i : I) (hi : i ∈ s) : 0 < d i := by
    by_contra! h
    change (a i : ℝ) + b i ≤ 0 at h
    have hZero : a i + b i = 0 := by
      have hCast : (a i + b i : ℕ) ≤ 0 := by exact_mod_cast h
      omega
    exact hD (by
      dsimp [D]
      rw [Finset.prod_eq_zero (f := fun j => a j + b j) hi hZero, mul_zero])
  let u := (D : ℝ) ^ (s.card : ℝ)⁻¹
  have hu : 0 < u := Real.rpow_pos_of_pos hDP _
  have huPow : u ^ s.card = (D : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDP.le, inv_mul_cancel₀ hk.ne', Real.rpow_one]
  have hAverage (t : ℕ) (f : I → ℕ) (ht : t ^ s.card ≤ C * ∏ i ∈ s, f i) :
      (t : ℝ) / u ≤ (∑ i ∈ s, (f i : ℝ) / d i) / s.card := by
    let ratio (i : I) : ℝ := (f i : ℝ) / d i
    have hRatio (i : I) (hi : i ∈ s) : 0 ≤ ratio i :=
      div_nonneg (Nat.cast_nonneg _) (hd i hi).le
    have hCancel : (D : ℝ) * (∏ i ∈ s, ratio i) = (C : ℝ) * ∏ i ∈ s, (f i : ℝ) := by
      have hCast : (D : ℝ) = (C : ℝ) * ∏ i ∈ s, d i := by
        simp [D, d, Nat.cast_prod]
      have hProd : (∏ i ∈ s, d i) ≠ 0 := (Finset.prod_pos hd).ne'
      rw [hCast]
      dsimp [ratio]
      rw [Finset.prod_div_distrib]
      field_simp
    have hPower : ((t : ℝ) / u) ^ s.card ≤ ∏ i ∈ s, ratio i := by
      rw [div_pow, huPow, div_le_iff₀ hDP, mul_comm _ (D : ℝ), hCancel]
      exact_mod_cast ht
    have hRoot := Real.rpow_le_rpow (by positivity : 0 ≤ ((t : ℝ) / u) ^ s.card)
      hPower (inv_nonneg.mpr hk.le)
    have hUndo : (((t : ℝ) / u) ^ s.card) ^ (s.card : ℝ)⁻¹ = (t : ℝ) / u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hk.ne', Real.rpow_one]
    rw [hUndo] at hRoot
    refine hRoot.trans ?_
    simpa using Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) ratio
      (by simp) (by simpa using hk) hRatio
  have hSum : (∑ i ∈ s, (a i : ℝ) / d i) + (∑ i ∈ s, (b i : ℝ) / d i) = s.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← add_div]
        exact div_self (hd i hi).ne'
      _ = _ := by simp
  have hScaled := add_le_add (hAverage x a hx) (hAverage y b hy)
  rw [← add_div, ← add_div, hSum, div_self hk.ne'] at hScaled
  have hadd : (x : ℝ) + (y : ℝ) ≤ u := by
    simpa using (div_le_iff₀ hu).mp hScaled
  have hResult : ((x : ℝ) + (y : ℝ)) ^ s.card ≤ (D : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hadd _).trans_eq huPow
  exact_mod_cast hResult

section Projections

variable {α I : Type*} [DecidableEq α] [Fintype I]

/-- A projection of a family of sets is its family of intersections with the mask. -/
def projection (F : Finset (Finset α)) (mask : Finset α) : Finset (Finset α) :=
  F.image (fun t => t ∩ mask)

/-- If each active coordinate is covered exactly k times, the product of the
projection cardinalities dominates the kth power of the family cardinality. -/
theorem card_pow_le_prod_projections (active : Finset α) (F : Finset (Finset α))
    (cover : I → Finset α) (k : ℕ) (hk : 0 < k)
    (hSupport : ∀ t ∈ F, t ⊆ active)
    (hCover : ∀ x ∈ active, (univ.filter (fun i => x ∈ cover i)).card = k) :
    F.card ^ k ≤ ∏ i, (projection F (cover i)).card := by
  classical
  induction active using Finset.induction_on generalizing F with
  | empty =>
      by_cases hF : F.Nonempty
      · have hSub : F ⊆ {∅} := by
          intro t ht
          exact Finset.mem_singleton.mpr (Finset.subset_empty.mp (hSupport t ht))
        have hSmall : F.card ≤ 1 := by simpa using Finset.card_le_card hSub
        have hPos (i : I) : 1 ≤ (projection F (cover i)).card :=
          Finset.card_pos.mpr (hF.image _)
        calc
          F.card ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hSmall k
          _ = 1 := one_pow _
          _ ≤ _ := by simpa using Finset.prod_le_prod' (s := univ) (fun i _ => hPos i)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hF, zero_pow hk.ne']
  | @insert x s hxs ih =>
      let absent := F.filter (fun t => x ∉ t)
      let present := F.filter (fun t => x ∈ t)
      let erased := present.image (fun t => t.erase x)
      let P := fun i => (projection F (cover i)).card
      let A := fun i => (projection absent (cover i)).card
      let B := fun i => (projection erased (cover i)).card
      have hA : ∀ t ∈ absent, t ⊆ s := by
        intro t ht y hy
        obtain ⟨htF, hxt⟩ := Finset.mem_filter.mp ht
        rcases Finset.mem_insert.mp (hSupport t htF hy) with rfl | h
        · exact (hxt hy).elim
        · exact h
      have hB : ∀ t ∈ erased, t ⊆ s := by
        intro t ht y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hne, hyu⟩ := Finset.mem_erase.mp hy
        exact (Finset.mem_insert.mp (hSupport u (Finset.mem_filter.mp hu).1 hyu)).resolve_left hne
      have hRest (z : α) (hz : z ∈ s) : (univ.filter (fun i => z ∈ cover i)).card = k :=
        hCover z (Finset.mem_insert_of_mem hz)
      have hFirst := ih absent hA hRest
      have hSecond := ih erased hB hRest
      change absent.card ^ k ≤ ∏ i, A i at hFirst
      change erased.card ^ k ≤ ∏ i, B i at hSecond
      have hCardErased : erased.card = present.card := by
        apply Finset.card_image_of_injOn
        intro t ht u hu hEq
        have hxt := (Finset.mem_filter.mp ht).2
        have hxu := (Finset.mem_filter.mp hu).2
        calc
          t = insert x (t.erase x) := (Finset.insert_erase hxt).symm
          _ = insert x (u.erase x) := congrArg (insert x) hEq
          _ = u := Finset.insert_erase hxu
      have hCard : absent.card + erased.card = F.card := by
        rw [hCardErased, add_comm]
        exact Finset.card_filter_add_card_filter_not _
      have hProjAbsent (i : I) : projection absent (cover i) ⊆ projection F (cover i) :=
        Finset.image_subset_image (Finset.filter_subset _ _)
      have hProjPresent (i : I) : projection present (cover i) ⊆ projection F (cover i) :=
        Finset.image_subset_image (Finset.filter_subset _ _)
      have hProjErase (i : I) :
          projection erased (cover i) = (projection present (cover i)).image (fun t => t.erase x) := by
        simp only [projection, erased, Finset.image_image, Function.comp_def]
        congr 1
        funext t
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      have hSmallErase (i : I) : B i ≤ (projection present (cover i)).card := by
        change (projection erased (cover i)).card ≤ _
        rw [hProjErase]
        exact Finset.card_image_le
      have hProjA (i : I) : A i ≤ P i := Finset.card_le_card (hProjAbsent i)
      have hProjB (i : I) : B i ≤ P i :=
        (hSmallErase i).trans (Finset.card_le_card (hProjPresent i))
      have hProjAdd (i : I) (hi : x ∈ cover i) : A i + B i ≤ P i := by
        have hDisjoint : Disjoint (projection absent (cover i)) (projection present (cover i)) := by
          rw [Finset.disjoint_left]
          intro t ht hu
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hu
          have hIn : x ∈ a ∩ cover i := hEq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hi⟩
          exact (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hIn).1
        calc
          A i + B i ≤ A i + (projection present (cover i)).card :=
            Nat.add_le_add_left (hSmallErase i) _
          _ = (projection absent (cover i) ∪ projection present (cover i)).card :=
            (Finset.card_union_of_disjoint hDisjoint).symm
          _ ≤ P i := Finset.card_le_card (Finset.union_subset (hProjAbsent i) (hProjPresent i))
      let seeing := (univ : Finset I).filter (fun i => x ∈ cover i)
      let other := (univ : Finset I).filter (fun i => x ∉ cover i)
      let C := ∏ i ∈ other, P i
      have hSeeing : seeing.card = k := hCover x (Finset.mem_insert_self x s)
      have hSplit (f : I → ℕ) : (∏ i ∈ seeing, f i) * (∏ i ∈ other, f i) = ∏ i, f i :=
        Finset.prod_filter_mul_prod_filter_not _ _ _
      have hInd (m : ℕ) (f : I → ℕ) (h : m ^ k ≤ ∏ i, f i) (hLe : ∀ i, f i ≤ P i) :
          m ^ seeing.card ≤ C * ∏ i ∈ seeing, f i := by
        rw [hSeeing]
        exact h.trans ((hSplit f).symm.le.trans (by
          rw [mul_comm C]
          exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i _ => hLe i)))
      have hJoined := pow_add_le_mul_prod_add seeing (hSeeing ▸ hk) C absent.card erased.card A B
        (hInd absent.card A hFirst hProjA) (hInd erased.card B hSecond hProjB)
      rw [hCard, hSeeing] at hJoined
      change F.card ^ k ≤ ∏ i, P i
      refine hJoined.trans ?_
      rw [← hSplit P, mul_comm (∏ i ∈ seeing, P i)]
      exact Nat.mul_le_mul_left C
        (Finset.prod_le_prod' fun i hi => hProjAdd i (Finset.mem_filter.mp hi).2)

end Projections

section Triangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The local view of a family records the triangles incident to each vertex. -/
theorem triangle_families_card_cube_le (F : Finset (Finset (Finset V)))
    (hTriples : ∀ t ∈ F, ∀ a ∈ t, a.card = 3) :
    F.card ^ 3 ≤ ∏ v : V, (F.image (fun t => t.filter (fun a => v ∈ a))).card := by
  classical
  let triples := (univ : Finset V).powersetCard 3
  let cover (v : V) := triples.filter (fun a => v ∈ a)
  have hSupp : ∀ t ∈ F, t ⊆ triples := by
    intro t ht a ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTriples t ht a ha⟩
  have hCover : ∀ a ∈ triples, (univ.filter (fun v => a ∈ cover v)).card = 3 := by
    intro a ha
    have hIn : (univ.filter (fun v => a ∈ cover v)) = a := by
      ext v
      simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, ha]
    rw [hIn, (Finset.mem_powersetCard.mp ha).2]
  have hLocal (v : V) : projection F (cover v) = F.image (fun t => t.filter (fun a => v ∈ a)) := by
    apply Finset.image_congr
    intro t ht
    ext a
    simp only [cover, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨ha, _, hv⟩ => ⟨ha, hv⟩, fun ⟨ha, hv⟩ => ⟨ha, hSupp t ht ha, hv⟩⟩
  simpa only [hLocal] using card_pow_le_prod_projections triples F cover 3 (by norm_num) hSupp hCover

/-- With three coordinates per triangle, a uniform local bound is raised
to one third of the number of vertices. -/
theorem triangle_families_card_le (F : Finset (Finset (Finset V)))
    (m L : ℕ) (hCard : Fintype.card V = m * 3)
    (hTriples : ∀ t ∈ F, ∀ a ∈ t, a.card = 3)
    (hLocal : ∀ v : V, (F.image (fun t => t.filter (fun a => v ∈ a))).card ≤ L) :
    F.card ≤ L ^ m := by
  have h := triangle_families_card_cube_le F hTriples
  have hProd : (∏ v : V, (F.image (fun t => t.filter (fun a => v ∈ a))).card) ≤ L ^ (m * 3) := by
    rw [← hCard]
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod' (s := univ) (fun v _ => hLocal v)
  have hCube := h.trans hProd
  rw [pow_mul] at hCube
  exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hCube

end Triangles

end FloodAsymmetryCover
end

section

/-!
# Slot counts with pairs in different blocks

Count ordered choices using the sizes of the remaining blocks. Reversal
pairs up all ordered choices. Cauchy–Schwarz bounds the number of choices
without a list of the possible block profiles.
-/

namespace FloodAsymmetrySlots

open Finset
open scoped BigOperators

variable {S : Type*}

/-- Ordered pairs of available positions in different blocks. -/
def separatedPairs {b : ℕ} (slots : Finset S) (block : S → Fin b) : Finset (S × S) :=
  (slots ×ˢ slots).filter (fun t => block t.1 ≠ block t.2)

/-- The largest even integer at most (b-1)r²/b. -/
def pairCap (b r : ℕ) : ℕ := 2 * (((b - 1) * r ^ 2) / (2 * b))

private theorem separatedPairs_card_add_fiber_squares {b : ℕ}
    (slots : Finset S) (block : S → Fin b) :
    (separatedPairs slots block).card +
      ∑ i : Fin b, (slots.filter (fun p => block p = i)).card ^ 2 = slots.card ^ 2 := by
  classical
  let group (i : Fin b) := slots.filter (fun p => block p = i)
  let same := (slots ×ˢ slots).filter (fun t => block t.1 = block t.2)
  have hSame : same.card = ∑ i : Fin b, (group i).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => block t.1)
      (t := univ) (s := same) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hFilter : same.filter (fun t => block t.1 = i) = group i ×ˢ group i := by
      ext t
      simp only [same, group, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hi⟩
        exact ⟨⟨hx, hi⟩, ⟨hy, hxy.symm.trans hi⟩⟩
      · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyi⟩⟩
        exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
    rw [hFilter, Finset.card_product, pow_two]
  rw [← hSame, add_comm]
  simpa only [same, separatedPairs, Finset.card_product, pow_two] using
    (Finset.card_filter_add_card_filter_not (s := slots ×ˢ slots)
      (fun t => block t.1 = block t.2))

private theorem card_mul_separatedPairs_le {b : ℕ} (hb : 0 < b)
    (slots : Finset S) (block : S → Fin b) :
    b * (separatedPairs slots block).card ≤ (b - 1) * slots.card ^ 2 := by
  classical
  let group (i : Fin b) := slots.filter (fun p => block p = i)
  have hGroups : slots.card = ∑ i : Fin b, (group i).card :=
    Finset.card_eq_sum_card_fiberwise (f := block) (fun _ _ => Finset.mem_univ _)
  have hCS : slots.card ^ 2 ≤ b * ∑ i : Fin b, (group i).card ^ 2 := by
    rw [hGroups]
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin b => ((group i).card : ℤ))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hPart : (separatedPairs slots block).card +
      (∑ i : Fin b, (group i).card ^ 2) = slots.card ^ 2 :=
    separatedPairs_card_add_fiber_squares slots block
  have hSplit : (b - 1) + 1 = b := by omega
  have hFin : b * (separatedPairs slots block).card + slots.card ^ 2 ≤
      (b - 1) * slots.card ^ 2 + slots.card ^ 2 := calc
    _ ≤ b * (separatedPairs slots block).card + b * ∑ i : Fin b, (group i).card ^ 2 :=
      Nat.add_le_add_left hCS _
    _ = b * slots.card ^ 2 := by rw [← mul_add, hPart]
    _ = ((b - 1) + 1) * slots.card ^ 2 := congrArg (fun k => k * slots.card ^ 2) hSplit.symm
    _ = _ := by rw [add_mul, one_mul]
  exact Nat.le_of_add_le_add_right hFin

/-- Ordered choices in different groups are maximal for balanced group sizes. -/
def balancedPairCap (b r : ℕ) : ℕ :=
  let a := r / b
  r ^ 2 + b * (a * (a + 1)) - (2 * a + 1) * r

/-- Ordered choices when m of the b groups have at most one remaining slot. -/
def pairCapWithSmallGroups (b m r : ℕ) : ℕ :=
  let a := (r - m) / (b - m)
  r ^ 2 + ((b - m) * (a * (a + 1)) + m * (2 * a)) - (2 * a + 1) * r

private theorem sq_secant (a g : ℕ) : (2 * a + 1) * g ≤ g ^ 2 + a * (a + 1) := by
  have hProd : 0 ≤ ((g : ℤ) - a) * ((g : ℤ) - a - 1) := by
    by_cases h : 0 < (g : ℤ) - a
    · exact mul_nonneg h.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact_mod_cast (show (2 * (a : ℤ) + 1) * g ≤ (g : ℤ) ^ 2 + a * (a + 1) by
    nlinarith only [hProd])

/-- Use the supporting line for the unrestricted groups and the stronger
linear bound for groups whose size is at most one. -/
theorem separatedPairs_card_le_of_small_groups {b : ℕ}
    (slots : Finset S) (block : S → Fin b) (small : Finset (Fin b))
    (hSmall : ∀ i ∈ small, (slots.filter (fun p => block p = i)).card ≤ 1) :
    (separatedPairs slots block).card ≤ pairCapWithSmallGroups b small.card slots.card := by
  classical
  let group (i : Fin b) := (slots.filter (fun p => block p = i)).card
  let a := (slots.card - small.card) / (b - small.card)
  let allowance (i : Fin b) := if i ∈ small then 2 * a else a * (a + 1)
  have hGroups : (∑ i : Fin b, group i) = slots.card :=
    (Finset.card_eq_sum_card_fiberwise (f := block) (fun _ _ => Finset.mem_univ _)).symm
  have hLine (i : Fin b) : (2 * a + 1) * group i ≤ group i ^ 2 + allowance i := by
    by_cases hi : i ∈ small
    · have hCard : group i ≤ 1 := hSmall i hi
      have h01 : group i = 0 ∨ group i = 1 := by omega
      rcases h01 with h | h <;> simp [allowance, hi, h, add_comm]
    · simpa only [allowance, if_neg hi] using sq_secant a (group i)
  have hAllowance : (∑ i : Fin b, allowance i) =
      (b - small.card) * (a * (a + 1)) + small.card * (2 * a) := by
    have hInside : (univ.filter fun i : Fin b => i ∈ small) = small := by ext; simp
    have hOutside : (univ.filter fun i : Fin b => i ∉ small) = univ \ small := by ext; simp
    simp only [allowance]
    rw [Finset.sum_ite, hInside, hOutside]
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), add_comm]
  have hSum : (2 * a + 1) * slots.card ≤
      (∑ i : Fin b, group i ^ 2) + ((b - small.card) * (a * (a + 1)) + small.card * (2 * a)) := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin b))) (fun i _ => hLine i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hGroups, hAllowance] at h
    exact h
  have hPart : (separatedPairs slots block).card + (∑ i : Fin b, group i ^ 2) = slots.card ^ 2 :=
    separatedPairs_card_add_fiber_squares slots block
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ (separatedPairs slots block).card + ((∑ i : Fin b, group i ^ 2) +
        ((b - small.card) * (a * (a + 1)) + small.card * (2 * a))) :=
      Nat.add_le_add_left hSum _
    _ = _ := by rw [← add_assoc, hPart]

/-- The general bound specializes to balanced group sizes. -/
theorem separatedPairs_card_le_balanced {b : ℕ} (slots : Finset S) (block : S → Fin b) :
    (separatedPairs slots block).card ≤ balancedPairCap b slots.card := by
  simpa [pairCapWithSmallGroups, balancedPairCap] using
    separatedPairs_card_le_of_small_groups slots block ∅ (by simp)

private theorem separatedPairs_even {b : ℕ} (slots : Finset S) (block : S → Fin b) :
    Even (separatedPairs slots block).card := by
  classical
  let lo := (slots ×ˢ slots).filter (fun t => block t.1 < block t.2)
  let hi := (slots ×ˢ slots).filter (fun t => block t.2 < block t.1)
  have hPart : separatedPairs slots block = lo ∪ hi := by
    ext t
    simp only [separatedPairs, lo, hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · exact ⟨ht, h.ne⟩
      · exact ⟨ht, h.ne'⟩
  have hDisjoint : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro t ht hu
    exact (not_lt_of_ge (Finset.mem_filter.mp ht).2.le) (Finset.mem_filter.mp hu).2
  let flip := (Equiv.prodComm S S).toEmbedding
  have hFlip : lo.map flip = hi := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hu
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, hb⟩
    · intro ht
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp ht
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hs
      exact Finset.mem_map.mpr
        ⟨t.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, hb⟩, by cases t; rfl⟩
  refine ⟨lo.card, ?_⟩
  rw [hPart, Finset.card_union_of_disjoint hDisjoint, ← hFlip, Finset.card_map]

/-- Cauchy–Schwarz and pair reversal bound the ordered choices for a pair. -/
theorem separatedPairs_card_le {b : ℕ} (hb : 0 < b) (slots : Finset S) (block : S → Fin b) :
    (separatedPairs slots block).card ≤ pairCap b slots.card := by
  obtain ⟨m, hm⟩ := separatedPairs_even slots block
  have hMul := card_mul_separatedPairs_le hb slots block
  rw [hm, ← two_mul, ← mul_assoc, mul_comm b 2] at hMul
  have hDiv : m ≤ (b - 1) * slots.card ^ 2 / (2 * b) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [mul_comm] using hMul)
  rw [hm, ← two_mul]
  exact Nat.mul_le_mul_left 2 hDiv

/-- The first p consecutive pairs of slots have different block labels. -/
def separatedPrefix {b : ℕ} (block : S → Fin b) : ℕ → List S → Prop
  | 0, _ => True
  | p + 1, u :: v :: rest => block u ≠ block v ∧ separatedPrefix block p rest
  | _ + 1, _ => False

/-- Place p constrained pairs and then q free slots using a bound on
the possible choices of the next pair at each remaining size. -/
def placementCapWith (cap : ℕ → ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => q.factorial
  | p + 1 => cap (2 * (p + 1) + q) * placementCapWith cap q p

/-- Placement bound using Cauchy–Schwarz and pair reversal. -/
def placementCap (b q : ℕ) : ℕ → ℕ := placementCapWith (pairCap b) q

variable [DecidableEq S]

private theorem card_le_factorial (slots : Finset S) (placements : Finset (List S))
    (hValid : ∀ l ∈ placements, l.Nodup ∧ l.toFinset = slots) :
    placements.card ≤ slots.card.factorial := by
  classical
  have hLength (l : ↥placements) : l.val.length = slots.card := by
    obtain ⟨hNodup, hSlots⟩ := hValid l.val l.property
    rw [← List.toFinset_card_of_nodup hNodup, hSlots]
  let index (l : ↥placements) (i : Fin slots.card) : ↥slots :=
    ⟨l.val.get (i.cast (hLength l).symm), by
      have hSubset : l.val.toFinset ⊆ slots := (hValid l.val l.property).2.le
      exact hSubset (List.mem_toFinset.mpr (List.get_mem _ _))⟩
  have hBijective (l : ↥placements) : Function.Bijective (index l) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp⟩
    intro i j hij
    have hGet := (hValid l.val l.property).1.get_inj_iff.mp (congrArg Subtype.val hij)
    exact Fin.ext (congrArg (fun j : Fin l.val.length => j.val) hGet)
  let encode (l : ↥placements) : Fin slots.card ≃ ↥slots :=
    Equiv.ofBijective (index l) (hBijective l)
  have hInjective : Function.Injective encode := by
    intro l m hEq
    apply Subtype.ext
    apply List.ext_get ((hLength l).trans (hLength m).symm)
    intro j hj _
    let i : Fin slots.card := ⟨j, (hLength l) ▸ hj⟩
    exact congrArg (fun f : Fin slots.card ≃ ↥slots => (f i).val) hEq
  let e : Fin slots.card ≃ ↥slots := Fintype.equivOfCardEq (by simp)
  calc
    placements.card = Fintype.card ↥placements := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin slots.card ≃ ↥slots) := Fintype.card_le_of_injective encode hInjective
    _ = slots.card.factorial := by rw [Fintype.card_equiv e, Fintype.card_fin]

/-- Bound a family of bijective placements with a prescribed number of
constrained pairs. Only the number of remaining positions enters the bound. -/
theorem card_le_placementCapWith {b : ℕ} (block : S → Fin b)
    (cap : ℕ → ℕ) (hCap : ∀ s : Finset S, (separatedPairs s block).card ≤ cap s.card)
    (p q : ℕ) (slots : Finset S) (placements : Finset (List S))
    (hCard : slots.card = 2 * p + q)
    (hValid : ∀ l ∈ placements, l.Nodup ∧ l.toFinset = slots ∧ separatedPrefix block p l) :
    placements.card ≤ placementCapWith cap q p := by
  classical
  induction p generalizing slots placements with
  | zero =>
      simpa [placementCapWith, hCard] using
        card_le_factorial slots placements (fun l hl => ⟨(hValid l hl).1, (hValid l hl).2.1⟩)
  | succ p ih =>
      let prefixes := (separatedPairs slots block).image (fun t => [t.1, t.2])
      have hMap : Set.MapsTo (fun l : List S => l.take 2)
          (placements : Set (List S)) (prefixes : Set (List S)) := by
        intro l hl
        have h := hValid l hl
        change l.take 2 ∈ prefixes
        rcases l with _ | ⟨u, _ | ⟨v, rest⟩⟩
        · exact False.elim h.2.2
        · exact False.elim h.2.2
        · have hu : u ∈ slots := by rw [← h.2.1]; simp
          have hv : v ∈ slots := by rw [← h.2.1]; simp
          have hDis : block u ≠ block v := (show _ ∧ _ from h.2.2).1
          exact Finset.mem_image.mpr
            ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hDis⟩, by simp⟩
      have hFiber (key : List S) (hk : key ∈ prefixes) :
          (placements.filter (fun l => l.take 2 = key)).card ≤ placementCapWith cap q p := by
        obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hmem, hsep⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
        have hne : v ≠ u := fun he => hsep (congrArg block he.symm)
        have hv' : v ∈ slots.erase u := Finset.mem_erase.mpr ⟨hne, hv⟩
        have hLeft : ((slots.erase u).erase v).card = 2 * p + q := by
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hCard]
          omega
        let sectionLists := placements.filter (fun l => l.take 2 = [u, v])
        let tails := sectionLists.image (List.drop 2)
        have recover (l : List S) (hl : l ∈ sectionLists) : u :: v :: l.drop 2 = l := by
          have h := List.take_append_drop 2 l
          rw [(Finset.mem_filter.mp hl).2] at h
          exact h
        have hSize : tails.card = sectionLists.card := by
          apply Finset.card_image_of_injOn
          intro f hf g hg h
          exact (recover f hf).symm.trans
            ((congrArg (fun t => u :: v :: t) h).trans (recover g hg))
        have hTails : ∀ l ∈ tails, l.Nodup ∧ l.toFinset = (slots.erase u).erase v ∧
            separatedPrefix block p l := by
          intro l hl
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨hnd, hslots, hsep⟩ := hValid f (Finset.mem_filter.mp hf).1
          rw [← recover f hf] at hnd hslots hsep
          have hNotU : u ∉ f.drop 2 := fun h =>
            (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h)
          have hNotV : v ∉ f.drop 2 := (List.nodup_cons.mp hnd.of_cons).1
          refine ⟨hnd.of_cons.of_cons, ?_, (show _ ∧ _ from hsep).2⟩
          ext a
          simp only [Finset.mem_erase, ← hslots, List.mem_toFinset, List.mem_cons]
          constructor
          · intro ha
            exact ⟨fun h => hNotV (h ▸ ha), fun h => hNotU (h ▸ ha), Or.inr (Or.inr ha)⟩
          · rintro ⟨hav, hau, ha | ha | ha⟩
            · exact (hau ha).elim
            · exact (hav ha).elim
            · exact ha
        have hBound := ih (slots.erase u |>.erase v) tails hLeft hTails
        rwa [hSize] at hBound
      have hPrefixes : prefixes.card ≤ cap slots.card :=
        Finset.card_image_le.trans (hCap slots)
      calc
        placements.card = ∑ key ∈ prefixes,
            (placements.filter (fun l => l.take 2 = key)).card :=
          Finset.card_eq_sum_card_fiberwise hMap
        _ ≤ ∑ _ ∈ prefixes, placementCapWith cap q p := Finset.sum_le_sum hFiber
        _ = prefixes.card * placementCapWith cap q p := by simp
        _ ≤ cap slots.card * placementCapWith cap q p := Nat.mul_le_mul_right _ hPrefixes
        _ = placementCapWith cap q (p + 1) := by rw [hCard]; rfl

/-- Bound placements by the Cauchy–Schwarz estimates for the prefix. -/
theorem card_le_placementCap {b : ℕ} (hb : 0 < b) (block : S → Fin b)
    (p q : ℕ) (slots : Finset S) (placements : Finset (List S))
    (hCard : slots.card = 2 * p + q)
    (hValid : ∀ l ∈ placements, l.Nodup ∧ l.toFinset = slots ∧ separatedPrefix block p l) :
    placements.card ≤ placementCap b q p :=
  card_le_placementCapWith block (pairCap b) (fun s => separatedPairs_card_le hb s block)
    p q slots placements hCard hValid

/-- A degree sequence with 20 incidences on twelve labels, each at most
twice, has at least eight doubled labels. -/
theorem eight_le_card_degree_two {I : Type*} (labels : Finset I) (d : I → ℕ)
    (hCard : labels.card = 12) (hSum : (∑ i ∈ labels, d i) = 20)
    (hDeg : ∀ i ∈ labels, d i ≤ 2) :
    8 ≤ (labels.filter (fun i => d i = 2)).card := by
  have hBound : (∑ i ∈ labels, d i) ≤ ∑ i ∈ labels, (1 + if d i = 2 then 1 else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := hDeg i hi
    split_ifs <;> omega
  rw [hSum, Finset.sum_add_distrib, Finset.sum_boole] at hBound
  simpa [hCard] using (show 8 ≤ (labels.filter (fun i => d i = 2)).card from by
    simp [hCard] at hBound
    omega)

/-- The eight repeated labels give an upper bound after the block and
slot orderings of a view are accounted for. -/
theorem local_count_le_of_separated_slots (slots : Finset S) (block : S → Fin 5)
    (placements : Finset (List S)) (views : ℕ) (hSlots : slots.card = 20)
    (hValid : ∀ l ∈ placements, l.Nodup ∧ l.toFinset = slots ∧ separatedPrefix block 8 l)
    (hOrderings : views * (Nat.factorial 5 * 2 ^ 23) ≤ placements.card) :
    views ≤ 799811085 := by
  have hCap := card_le_placementCap (by norm_num : 0 < 5)
    block 8 4 slots placements (by simpa using hSlots) hValid
  norm_num [placementCap, placementCapWith, pairCap, Nat.factorial] at hCap hOrderings
  omega

/-- A slot encoding with independently ordered blocks and binary choices
gives the required multiplicity automatically. -/
theorem local_count_le_of_slot_encoding {View : Type*} [Fintype View]
    (slots : Finset S) (block : S → Fin 5) (hSlots : slots.card = 20)
    (code : (View × Equiv.Perm (Fin 5) × (Fin 23 → Bool)) ↪ List S)
    (hValid : ∀ c, (code c).Nodup ∧ (code c).toFinset = slots ∧
      separatedPrefix block 8 (code c)) :
    Fintype.card View ≤ 799811085 := by
  let placements := Finset.univ.map code
  have hSize : placements.card = Fintype.card View * (Nat.factorial 5 * 2 ^ 23) := by
    simp [placements, Fintype.card_perm]
  refine local_count_le_of_separated_slots slots block placements (Fintype.card View)
    hSlots ?_ hSize.ge
  intro l hl
  obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hl
  exact hValid c

end FloodAsymmetrySlots
end

section

/-!
# Encoding the exterior triangles at one vertex

An ordered array retains the five blocks and both pairs in every block.
Reading the array as nested finite sets recovers the original triangle
view. Labelled copies then retain the independent swaps of repeated labels.
-/

namespace FloodAsymmetrySlotCode

open Finset FloodAsymmetrySlots
open scoped BigOperators

noncomputable section

/-- A block, a vertex within it, and a label of that vertex. -/
abbrev Slot := Fin 5 × Fin 2 × Fin 2

private abbrev Ordering :=
  Equiv.Perm (Fin 5) × (Fin 5 → Equiv.Perm (Fin 2)) ×
    (Fin 5 → Fin 2 → Equiv.Perm (Fin 2))

private def reorderEquiv (order : Ordering) : Equiv.Perm Slot where
  toFun s := (order.1 s.1, order.2.1 s.1 s.2.1, order.2.2 s.1 s.2.1 s.2.2)
  invFun s :=
    let i := order.1.symm s.1
    let j := (order.2.1 i).symm s.2.1
    (i, j, (order.2.2 i j).symm s.2.2)
  left_inv := by rintro ⟨i, j, k⟩; simp
  right_inv := by rintro ⟨i, j, k⟩; simp

private def reorder {A : Type*} (label : Slot → A) (order : Ordering) : Slot → A :=
  fun s => label (reorderEquiv order s)

private theorem image_univ_perm {I B : Type*} [Fintype I] [DecidableEq B]
    (f : I → B) (p : Equiv.Perm I) :
    univ.image (fun i => f (p i)) = univ.image f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨p i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨p.symm i, by simpa using h⟩

section ReadView

variable {A : Type*} [DecidableEq A]

private def readPair (label : Slot → A) (i : Fin 5) (j : Fin 2) : Finset A :=
  univ.image (fun k : Fin 2 => label (i, j, k))

private def readBlock (label : Slot → A) (i : Fin 5) : Finset (Finset A) :=
  univ.image (readPair label i)

private def readView (label : Slot → A) : Finset (Finset (Finset A)) :=
  univ.image (readBlock label)

private theorem readPair_reorder (label : Slot → A) (order : Ordering)
    (i : Fin 5) (j : Fin 2) :
    readPair (reorder label order) i j = readPair label (order.1 i) (order.2.1 i j) :=
  image_univ_perm (fun k => label (order.1 i, order.2.1 i j, k)) (order.2.2 i j)

private theorem readBlock_reorder (label : Slot → A) (order : Ordering) (i : Fin 5) :
    readBlock (reorder label order) i = readBlock label (order.1 i) := by
  unfold readBlock
  rw [← image_univ_perm (readPair label (order.1 i)) (order.2.1 i)]
  exact Finset.image_congr (fun j _ => readPair_reorder label order i j)

private theorem readView_reorder (label : Slot → A) (order : Ordering) :
    readView (reorder label order) = readView label := by
  unfold readView
  rw [← image_univ_perm (readBlock label) order.1]
  exact Finset.image_congr (fun i _ => readBlock_reorder label order i)

/-- Each stage of the nested reading recovers the corresponding ordering. -/
private theorem reorder_injective (label : Slot → A)
    (hBlock : Function.Injective (readBlock label))
    (hPair : ∀ i, Function.Injective (readPair label i))
    (hLabel : ∀ i j, Function.Injective (fun k : Fin 2 => label (i, j, k))) :
    Function.Injective (reorder label) := by
  intro p q h
  have hFirst (i : Fin 5) : p.1 i = q.1 i := by
    apply hBlock
    simpa only [readBlock_reorder] using congrArg (fun L => readBlock L i) h
  have hSecond (i : Fin 5) (j : Fin 2) : p.2.1 i j = q.2.1 i j := by
    apply hPair (p.1 i)
    have hRead := congrArg (fun L => readPair L i j) h
    rw [readPair_reorder, readPair_reorder, ← hFirst i] at hRead
    exact hRead
  have hThird (i : Fin 5) (j k : Fin 2) : p.2.2 i j k = q.2.2 i j k := by
    apply hLabel (p.1 i) (p.2.1 i j)
    have hAt := congrArg (fun L : Slot → A => L (i, j, k)) h
    change label (p.1 i, p.2.1 i j, p.2.2 i j k) =
      label (q.1 i, q.2.1 i j, q.2.2 i j k) at hAt
    rwa [← hFirst i, ← hSecond i j] at hAt
  exact Prod.ext (Equiv.ext hFirst)
    (Prod.ext (funext fun i => Equiv.ext (hSecond i))
      (funext fun i => funext fun j => Equiv.ext (hThird i j)))

omit [DecidableEq A] in
private theorem reorder_block_injective (label : Slot → A) (p : Ordering)
    (hDistinct : ∀ i, Function.Injective (fun jk : Fin 2 × Fin 2 => label (i, jk.1, jk.2)))
    (i : Fin 5) :
    Function.Injective (fun jk : Fin 2 × Fin 2 => reorder label p (i, jk.1, jk.2)) := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have hPair : (p.2.1 i j, p.2.2 i j k) = (p.2.1 i j', p.2.2 i j' k') :=
    hDistinct (p.1 i) h
  have hj := (p.2.1 i).injective (congrArg Prod.fst hPair)
  subst j'
  exact Prod.ext rfl ((p.2.2 i j).injective (congrArg Prod.snd hPair))

end ReadView

private abbrev Copy := (Fin 8 × Fin 2) ⊕ Fin 4
private abbrev CopySwap := Fin 8 → Equiv.Perm (Fin 2)

private def firstCopies (i : Fin 8) : List Copy := [Sum.inl (i, 0), Sum.inl (i, 1)]

private def copyOrder : List Copy :=
  (List.finRange 8).flatMap firstCopies ++ (List.finRange 4).map Sum.inr

private theorem mem_copyOrder (c : Copy) : c ∈ copyOrder := by
  cases c with
  | inl p =>
      obtain ⟨i, j⟩ := p
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_finRange i, ?_⟩
      fin_cases j <;> simp [firstCopies]
  | inr i =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem copyOrder_nodup : copyOrder.Nodup := by
  unfold copyOrder
  apply List.nodup_append'.mpr
  refine ⟨?_, (List.nodup_finRange 4).map Sum.inr_injective, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp [firstCopies], (List.nodup_finRange 8).imp ?_⟩
    intro i j hij c hi hj
    have h₁ : ∃ b : Fin 2, c = Sum.inl (i, b) := by
      simp only [firstCopies, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    have h₂ : ∃ b : Fin 2, c = Sum.inl (j, b) := by
      simp only [firstCopies, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact hij (congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb)))
  · intro c hc hd
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    simp [firstCopies] at hi

private def swapCopies (p : CopySwap) : Equiv.Perm Copy where
  toFun c := match c with
    | Sum.inl (i, j) => Sum.inl (i, p i j)
    | Sum.inr i => Sum.inr i
  invFun c := match c with
    | Sum.inl (i, j) => Sum.inl (i, (p i).symm j)
    | Sum.inr i => Sum.inr i
  left_inv := by rintro (⟨i, j⟩ | i) <;> simp
  right_inv := by rintro (⟨i, j⟩ | i) <;> simp

private theorem swapCopies_injective : Function.Injective swapCopies := by
  intro p q h
  funext i
  apply Equiv.ext
  intro j
  have hAt := congrArg (fun e : Equiv.Perm Copy => e (Sum.inl (i, j))) h
  exact congrArg Prod.snd (Sum.inl.inj hAt)

private def copyColor {A : Type*} (paired : Fin 8 → A) (free : Fin 4 → A) : Copy → A :=
  Sum.elim (fun s => paired s.1) free

private theorem swapCopies_preserves_color {A : Type*} (paired : Fin 8 → A)
    (free : Fin 4 → A) (p : CopySwap) (c : Copy) :
    copyColor paired free (swapCopies p c) = copyColor paired free c := by
  rcases c with ⟨i, j⟩ | i <;> rfl

private theorem separatedPrefix_flatMap {I S : Type*} {b : ℕ} (block : S → Fin b)
    (l : List I) (f : I → Fin 2 → S) (tail : List S)
    (h : ∀ i ∈ l, block (f i 0) ≠ block (f i 1)) :
    separatedPrefix block l.length (l.flatMap (fun i => [f i 0, f i 1]) ++ tail) := by
  induction l with
  | nil => trivial
  | cons i rest ih =>
      change block (f i 0) ≠ block (f i 1) ∧
        separatedPrefix block rest.length (rest.flatMap (fun j => [f j 0, f j 1]) ++ tail)
      exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩

private theorem separatedPrefix_copyOrder {f : Copy → Slot}
    (h : ∀ i, (f (Sum.inl (i, 0))).1 ≠ (f (Sum.inl (i, 1))).1) :
    separatedPrefix Prod.fst 8 (copyOrder.map f) := by
  have hp := separatedPrefix_flatMap Prod.fst (List.finRange 8)
    (fun i j => f (Sum.inl (i, j))) ((List.finRange 4).map (fun i => f (Sum.inr i)))
    (fun i _ => h i)
  simpa only [copyOrder, List.map_append, List.map_flatMap, List.map_map,
    Function.comp_def, firstCopies, List.map_cons, List.map_nil, List.length_finRange] using hp

private def colorEquiv {A C S : Type*} [DecidableEq A] [Fintype C] [Fintype S]
    (source : C → A) (target : S → A)
    (h : ∀ a, Fintype.card {x // source x = a} = Fintype.card {y // target y = a}) : C ≃ S :=
  ((Equiv.sigmaFiberEquiv source).symm.trans
    (Equiv.sigmaCongrRight (fun a => Fintype.equivOfCardEq (h a)))).trans
      (Equiv.sigmaFiberEquiv target)

private theorem colorEquiv_preserves {A C S : Type*} [DecidableEq A] [Fintype C] [Fintype S]
    (source : C → A) (target : S → A)
    (h : ∀ a, Fintype.card {x // source x = a} = Fintype.card {y // target y = a}) (c : C) :
    target (colorEquiv source target h c) = source c :=
  (Fintype.equivOfCardEq (h (source c)) ⟨c, rfl⟩).property

private theorem eq_of_same_block_label {A : Type*} (label : Slot → A)
    (hBlock : ∀ i, Function.Injective (fun jk : Fin 2 × Fin 2 => label (i, jk.1, jk.2)))
    {s t : Slot} (hi : s.1 = t.1) (ha : label s = label t) : s = t := by
  obtain ⟨i, jk⟩ := s
  obtain ⟨j, lm⟩ := t
  change i = j at hi
  subst j
  exact Prod.ext rfl (hBlock i ha)

private theorem card_le_of_ordered_views {A View : Type*} [DecidableEq A] [Fintype View]
    (canonical : View → Slot → A)
    (hViews : Function.Injective (fun v => readView (canonical v)))
    (hBlock : ∀ v, Function.Injective (readBlock (canonical v)))
    (hPair : ∀ v i, Function.Injective (readPair (canonical v) i))
    (hDistinct : ∀ v i,
      Function.Injective (fun jk : Fin 2 × Fin 2 => canonical v (i, jk.1, jk.2)))
    (paired : Fin 8 → A) (free : Fin 4 → A)
    (hCounts : ∀ v a, Fintype.card {c // copyColor paired free c = a} =
      Fintype.card {s // canonical v s = a}) :
    Fintype.card View ≤ 799811085 := by
  classical
  let ordered (v : View × Ordering) := reorder (canonical v.1) v.2
  have hOrdered : Function.Injective ordered := by
    rintro ⟨v, p⟩ ⟨w, q⟩ h
    have hView : v = w := hViews (by
      simpa only [ordered, readView_reorder] using congrArg readView h)
    subst w
    have hOrder : p = q := by
      refine reorder_injective (canonical v) (hBlock v) (hPair v) ?_ h
      intro i j k l hkl
      have hPairEq : (j, k) = (j, l) := hDistinct v i hkl
      exact congrArg Prod.snd hPairEq
    exact Prod.ext rfl hOrder
  have hOrderedCount (v : View × Ordering) (a : A) :
      Fintype.card {s // ordered v s = a} = Fintype.card {s // canonical v.1 s = a} :=
    Fintype.card_congr (Equiv.subtypeEquiv (reorderEquiv v.2) (fun _ => Iff.rfl))
  let base (v : View × Ordering) : Copy ≃ Slot :=
    colorEquiv (copyColor paired free) (ordered v)
      (fun a => (hCounts v.1 a).trans (hOrderedCount v a).symm)
  let Record := (View × Ordering) × CopySwap
  let placement (p : Record) : Copy ≃ Slot := (swapCopies p.2).trans (base p.1)
  have hColor (p : Record) (c : Copy) : ordered p.1 (placement p c) = copyColor paired free c :=
    (colorEquiv_preserves _ _ _ (swapCopies p.2 c)).trans (swapCopies_preserves_color paired free p.2 c)
  let encode (p : Record) : List Slot := copyOrder.map (fun c => placement p c)
  have hEncode : Function.Injective encode := by
    intro p q hpq
    have hPlace (c : Copy) : placement p c = placement q c :=
      List.map_inj_left.mp hpq c (mem_copyOrder c)
    have hRead : ordered p.1 = ordered q.1 := by
      funext s
      obtain ⟨c, rfl⟩ := (placement p).surjective s
      rw [hColor p c, hPlace c, hColor q c]
    have hFirst := hOrdered hRead
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    change p₁ = q₁ at hFirst
    subst q₁
    have hSwap : p₂ = q₂ := by
      apply swapCopies_injective
      apply Equiv.ext
      intro c
      exact (base p₁).injective (hPlace c)
    exact Prod.ext rfl hSwap
  have hValid (p : Record) : (encode p).Nodup ∧ (encode p).toFinset = univ ∧
      separatedPrefix Prod.fst 8 (encode p) := by
    refine ⟨copyOrder_nodup.map (placement p).injective, ?_, separatedPrefix_copyOrder ?_⟩
    · apply Finset.eq_univ_of_forall
      intro s
      obtain ⟨c, rfl⟩ := (placement p).surjective s
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, mem_copyOrder c, rfl⟩)
    · intro i hi
      let first : Copy := Sum.inl (i, 0)
      let second : Copy := Sum.inl (i, 1)
      have hEqualLabel : ordered p.1 (placement p first) =
          ordered p.1 (placement p second) :=
        (hColor p first).trans (hColor p second).symm
      have hEqualSlot := eq_of_same_block_label (ordered p.1)
        (reorder_block_injective _ _ (hDistinct p.1.1)) hi hEqualLabel
      have hEqualCopy : first = second := (placement p).injective hEqualSlot
      have hNe : first ≠ second := by simp [first, second]
      exact hNe hEqualCopy
  let codes : Finset (List Slot) := univ.map ⟨encode, hEncode⟩
  have hSize : codes.card = Fintype.card View * (Nat.factorial 5 * 2 ^ 23) := by
    simp [codes, Record, Ordering, CopySwap, Fintype.card_perm, Nat.factorial, mul_assoc]
  refine local_count_le_of_separated_slots univ Prod.fst codes (Fintype.card View)
    (by simp) ?_ hSize.ge
  intro l hl
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hl
  exact hValid p

section TriangleViews

variable {A : Type*} [DecidableEq A]

/-- Five triangles through one fixed vertex, recorded as two disjoint
two-element label sets for each triangle. -/
structure ViewShape (view : Finset (Finset (Finset A))) : Prop where
  blocks : view.card = 5
  pairs : ∀ t ∈ view, t.card = 2
  labels : ∀ t ∈ view, ∀ p ∈ t, p.card = 2
  disjoint_labels : ∀ t ∈ view, ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint p q

/-- Count how many neighbouring vertices in the five triangles use a label. -/
def viewMultiplicity (view : Finset (Finset (Finset A))) (a : A) : ℕ :=
  ∑ t ∈ view, ∑ p ∈ t, (if a ∈ p then 1 else 0)

private def pick {I : Type*} (s : Finset I) {n : ℕ} (hs : s.card = n) (i : Fin n) : ↥s :=
  (s.equivFinOfCardEq hs).symm i

private theorem pick_image {I : Type*} [DecidableEq I] (s : Finset I) {n : ℕ}
    (hs : s.card = n) :
    univ.image (fun i => (pick s hs i).val) = s := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (pick s hs i).property
  · intro ha
    obtain ⟨i, hi⟩ := (s.equivFinOfCardEq hs).symm.surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private theorem pick_val_injective {I : Type*} (s : Finset I) {n : ℕ} (hs : s.card = n) :
    Function.Injective (fun i => (pick s hs i).val) :=
  fun _ _ h => (s.equivFinOfCardEq hs).symm.injective (Subtype.ext h)

private def blockAt {view : Finset (Finset (Finset A))} (h : ViewShape view) (i : Fin 5) : ↥view :=
  pick view h.blocks i

private def pairAt {view : Finset (Finset (Finset A))} (h : ViewShape view) (i : Fin 5)
    (j : Fin 2) : ↥(blockAt h i).val :=
  pick (blockAt h i).val (h.pairs _ (blockAt h i).property) j

private def labelAt {view : Finset (Finset (Finset A))} (h : ViewShape view)
    (i : Fin 5) (j k : Fin 2) : ↥(pairAt h i j).val :=
  pick (pairAt h i j).val (h.labels _ (blockAt h i).property _ (pairAt h i j).property) k

private def canonicalLabels {view : Finset (Finset (Finset A))} (h : ViewShape view) : Slot → A :=
  fun s => (labelAt h s.1 s.2.1 s.2.2).val

private theorem readPair_canonical {view : Finset (Finset (Finset A))} (h : ViewShape view)
    (i : Fin 5) (j : Fin 2) :
    readPair (canonicalLabels h) i j = (pairAt h i j).val :=
  pick_image (pairAt h i j).val
    (h.labels _ (blockAt h i).property _ (pairAt h i j).property)

private theorem readBlock_canonical {view : Finset (Finset (Finset A))} (h : ViewShape view)
    (i : Fin 5) : readBlock (canonicalLabels h) i = (blockAt h i).val := by
  calc
    readBlock (canonicalLabels h) i = univ.image (fun j => (pairAt h i j).val) :=
      Finset.image_congr (fun j _ => readPair_canonical h i j)
    _ = _ := pick_image (blockAt h i).val (h.pairs _ (blockAt h i).property)

private theorem readView_canonical {view : Finset (Finset (Finset A))} (h : ViewShape view) :
    readView (canonicalLabels h) = view := by
  calc
    readView (canonicalLabels h) = univ.image (fun i => (blockAt h i).val) :=
      Finset.image_congr (fun i _ => readBlock_canonical h i)
    _ = _ := pick_image view h.blocks

private theorem canonical_block_injective {view : Finset (Finset (Finset A))} (h : ViewShape view) :
    Function.Injective (readBlock (canonicalLabels h)) := by
  intro i j hEq
  rw [readBlock_canonical, readBlock_canonical] at hEq
  exact pick_val_injective view h.blocks hEq

private theorem canonical_pair_injective {view : Finset (Finset (Finset A))} (h : ViewShape view)
    (i : Fin 5) : Function.Injective (readPair (canonicalLabels h) i) := by
  intro j k hEq
  rw [readPair_canonical, readPair_canonical] at hEq
  exact pick_val_injective (blockAt h i).val (h.pairs _ (blockAt h i).property) hEq

omit [DecidableEq A] in
private theorem canonical_block_distinct {view : Finset (Finset (Finset A))} (h : ViewShape view)
    (i : Fin 5) :
    Function.Injective (fun jk : Fin 2 × Fin 2 => canonicalLabels h (i, jk.1, jk.2)) := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ he
  change (labelAt h i j k).val = (labelAt h i j' k').val at he
  by_cases hj : j = j'
  · subst j'
    exact Prod.ext rfl (pick_val_injective _ _ he)
  · have hp : (pairAt h i j).val ≠ (pairAt h i j').val :=
      fun hEq => hj (pick_val_injective _ _ hEq)
    have hDis := h.disjoint_labels _ (blockAt h i).property _ (pairAt h i j).property
      _ (pairAt h i j').property hp
    have hOther : (labelAt h i j k).val ∈ (pairAt h i j').val := by
      rw [he]
      exact (labelAt h i j' k').property
    exact (Finset.disjoint_left.mp hDis (labelAt h i j k).property hOther).elim

private theorem card_label_fiber_eq_multiplicity (label : Slot → A) (a : A)
    (hBlock : Function.Injective (readBlock label))
    (hPair : ∀ i, Function.Injective (readPair label i))
    (hLabel : ∀ i j, Function.Injective (fun k : Fin 2 => label (i, j, k))) :
    Fintype.card {s // label s = a} = viewMultiplicity (readView label) a := by
  calc
    _ = ∑ s : Slot, (if label s = a then (1 : ℕ) else 0) := by
      simp only [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    _ = ∑ i : Fin 5, ∑ j : Fin 2, ∑ k : Fin 2, (if label (i, j, k) = a then (1 : ℕ) else 0) := by
      simp only [← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := by
      unfold viewMultiplicity readView
      rw [Finset.sum_image (fun i _ j _ h => hBlock h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold readBlock
      rw [Finset.sum_image (fun j _ k _ h => hPair i h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ b ∈ readPair label i j, (if b = a then (1 : ℕ) else 0) := by
          unfold readPair
          rw [Finset.sum_image (fun k _ l _ h => hLabel i j h)]
        _ = _ := by simp

end TriangleViews

/-- The shape accounts for all twenty occurrences in a view. -/
theorem ViewShape.sum_multiplicities {A : Type*} [Fintype A] [DecidableEq A]
    {view : Finset (Finset (Finset A))} (h : ViewShape view) :
    (∑ a : A, viewMultiplicity view a) = 20 := by
  have hLabel (i : Fin 5) (j : Fin 2) :
      Function.Injective (fun k : Fin 2 => canonicalLabels h (i, j, k)) := by
    intro k l he
    have hPairEq : (j, k) = (j, l) := canonical_block_distinct h i he
    exact congrArg Prod.snd hPairEq
  calc
    _ = ∑ a : A, Fintype.card {s // canonicalLabels h s = a} := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hFiber := card_label_fiber_eq_multiplicity (canonicalLabels h) a
        (canonical_block_injective h) (canonical_pair_injective h) hLabel
      rw [readView_canonical] at hFiber
      exact hFiber.symm
    _ = Fintype.card (Σ a : A, {s // canonicalLabels h s = a}) := Fintype.card_sigma.symm
    _ = Fintype.card Slot := Fintype.card_congr (Equiv.sigmaFiberEquiv (canonicalLabels h))
    _ = 20 := by simp

private def copyFiber {A : Type*} (d : A → ℕ) (a : A) :
    Fin (d a) ≃ {c : Σ b : A, Fin (d b) // c.1 = a} where
  toFun j := ⟨⟨a, j⟩, rfl⟩
  invFun c := c.property ▸ c.val.2
  left_inv := by intro j; rfl
  right_inv := by
    rintro ⟨⟨b, j⟩, h⟩
    cases h
    rfl

private theorem exists_copy_profile {A : Type*} [Fintype A] [DecidableEq A]
    (d : A → ℕ) (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card) :
    ∃ (paired : Fin 8 → A) (free : Fin 4 → A),
      ∀ a, Fintype.card {c // copyColor paired free c = a} = d a := by
  classical
  obtain ⟨selected, hSub, hCard⟩ := Finset.exists_subset_card_eq hEight
  let paired (i : Fin 8) := (pick selected hCard i).val
  have hTwo (i : Fin 8) : d (paired i) = 2 :=
    (Finset.mem_filter.mp (hSub (pick selected hCard i).property)).2
  let Copies := Σ a : A, Fin (d a)
  let first : Fin 8 × Fin 2 ↪ Copies :=
    ⟨fun p => ⟨paired p.1, p.2.cast (hTwo p.1).symm⟩, by
      rintro ⟨i, j⟩ ⟨k, l⟩ h
      have hi : i = k := pick_val_injective selected hCard (congrArg Sigma.fst h)
      subst k
      exact Prod.ext rfl (Fin.ext (congrArg (fun c : Copies => c.2.val) h))⟩
  let lead : Fin 8 × Fin 2 ≃ ↥(Set.range first) := Equiv.ofInjective first first.injective
  have hFirst : Fintype.card ↥(Set.range first) = 16 := by
    rw [← Fintype.card_congr lead]
    simp
  have hCopies : Fintype.card Copies = 20 := by
    simpa only [Copies, Fintype.card_sigma, Fintype.card_fin] using hSum
  have hLast : Fintype.card {c : Copies // c ∉ Set.range first} = 4 := by
    rw [Fintype.card_subtype_compl, hCopies, hFirst]
  let tail : Fin 4 ≃ {c : Copies // c ∉ Set.range first} := (Fintype.equivFinOfCardEq hLast).symm
  let e : Copy ≃ Copies := (Equiv.sumCongr lead tail).trans (Equiv.sumCompl (· ∈ Set.range first))
  let free (i : Fin 4) := (tail i).val.1
  have hColor (c : Copy) : (e c).1 = copyColor paired free c := by cases c <;> rfl
  refine ⟨paired, free, fun a => ?_⟩
  calc
    Fintype.card {c // copyColor paired free c = a} = Fintype.card {c : Copies // c.1 = a} :=
      Fintype.card_congr (Equiv.subtypeEquiv e (fun c => by rw [hColor c]))
    _ = d a := by rw [← Fintype.card_congr (copyFiber d a), Fintype.card_fin]

/-- Bound all families of five-triangle views with one fixed multiplicity
profile. The slot encoding is built from the triangle shapes and the
eight repeated labels. All assumptions also allow an empty family. -/
theorem triangle_views_card_le {A : Type*} [Fintype A] [DecidableEq A]
    (views : Finset (Finset (Finset (Finset A)))) (d : A → ℕ)
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hShape : ∀ v ∈ views, ViewShape v)
    (hMultiplicity : ∀ v ∈ views, ∀ a, viewMultiplicity v a = d a) :
    views.card ≤ 799811085 := by
  obtain ⟨paired, free, hCopies⟩ := exists_copy_profile d hSum hEight
  let label (v : ↥views) := canonicalLabels (hShape v.val v.property)
  have hView : Function.Injective (fun v => readView (label v)) := by
    intro v w he
    apply Subtype.ext
    simpa only [label, readView_canonical] using he
  have hBlock (v : ↥views) : Function.Injective (readBlock (label v)) :=
    canonical_block_injective (hShape v.val v.property)
  have hPair (v : ↥views) (i) : Function.Injective (readPair (label v) i) :=
    canonical_pair_injective (hShape v.val v.property) i
  have hDistinct (v : ↥views) (i) :
      Function.Injective (fun jk : Fin 2 × Fin 2 => label v (i, jk.1, jk.2)) :=
    canonical_block_distinct (hShape v.val v.property) i
  have hLabels (v : ↥views) (i j) : Function.Injective (fun k : Fin 2 => label v (i, j, k)) := by
    intro k l he
    have hPairEq : (j, k) = (j, l) := hDistinct v i he
    exact congrArg Prod.snd hPairEq
  have hProfile (v : ↥views) (a : A) :
      Fintype.card {c // copyColor paired free c = a} = Fintype.card {s // label v s = a} := by
    rw [hCopies, card_label_fiber_eq_multiplicity (label v) a (hBlock v) (hPair v) (hLabels v)]
    rw [show readView (label v) = v.val from readView_canonical (hShape v.val v.property)]
    exact (hMultiplicity v.val v.property a).symm
  simpa only [Fintype.card_coe] using
    card_le_of_ordered_views label hView hBlock hPair hDistinct paired free hProfile

section ResidualRows

private abbrev RowSlot := Fin 10 × Fin 2
private abbrev RowOrdering := Equiv.Perm (Fin 10) × (Fin 10 → Equiv.Perm (Fin 2))

private def rowReorder (p : RowOrdering) : Equiv.Perm RowSlot where
  toFun s := (p.1 s.1, p.2 s.1 s.2)
  invFun s := let i := p.1.symm s.1; (i, (p.2 i).symm s.2)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by rintro ⟨i, j⟩; simp

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Number of pairs in an exterior row carrying a given label. -/
def rowMultiplicity (row : Finset (Finset A)) (a : A) : ℕ :=
  (row.filter (fun p => a ∈ p)).card

private def rowPair (label : RowSlot → A) (i : Fin 10) : Finset A :=
  univ.image (fun j : Fin 2 => label (i, j))

private abbrev RowRecord (rows : Finset (Finset (Finset A))) :=
  (↥rows × RowOrdering) × CopySwap

set_option maxHeartbeats 800000 in
private theorem exists_residual_row_encoding
    (rows : Finset (Finset (Finset A))) (d : A → ℕ)
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hSize : ∀ v ∈ rows, v.card = 10)
    (hPairs : ∀ v ∈ rows, ∀ p ∈ v, p.card = 2)
    (hMultiplicity : ∀ v ∈ rows, ∀ a, rowMultiplicity v a = d a) :
    ∃ (color : Copy → A) (e : RowRecord rows ↪ (Copy ≃ RowSlot)),
      (∀ a, Fintype.card {c // color c = a} = d a) ∧
      ∀ u i, rowPair (color ∘ (e u).symm) i ∈ u.1.1.val ∧
        Function.Injective (fun j => (color ∘ (e u).symm) (i, j)) := by

  classical
  obtain ⟨paired, free, hCopies⟩ := exists_copy_profile d hSum hEight
  let pair (v : ↥rows) (i : Fin 10) : ↥v.val := pick v.val (hSize v.val v.property) i
  let pairCard (v : ↥rows) (i : Fin 10) : (pair v i).val.card = 2 :=
    hPairs v.val v.property _ (pair v i).property
  let label (v : ↥rows) (s : RowSlot) : A :=
    (pick (pair v s.1).val (pairCard v s.1) s.2).val
  have hPair (v : ↥rows) (i : Fin 10) : rowPair (label v) i = (pair v i).val :=
    pick_image (pair v i).val (pairCard v i)
  have hRead (v : ↥rows) : univ.image (rowPair (label v)) = v.val := by
    exact (Finset.image_congr (fun i _ => hPair v i)).trans
      (pick_image v.val (hSize v.val v.property))
  have hPairInj (v : ↥rows) : Function.Injective (fun i => (pair v i).val) :=
    pick_val_injective v.val (hSize v.val v.property)
  have hLabelInj (v : ↥rows) (i : Fin 10) : Function.Injective (fun j => label v (i, j)) :=
    pick_val_injective (pair v i).val (pairCard v i)
  let order (v : ↥rows × RowOrdering) : RowSlot → A := (label v.1) ∘ rowReorder v.2
  have hOrderedPair (v : ↥rows × RowOrdering) (i : Fin 10) :
      rowPair (order v) i = (pair v.1 (v.2.1 i)).val :=
    (image_univ_perm (fun j => label v.1 (v.2.1 i, j)) (v.2.2 i)).trans
      (hPair v.1 (v.2.1 i))
  have hOrderedRead (v : ↥rows × RowOrdering) : univ.image (rowPair (order v)) = v.1.val := by
    calc
      _ = univ.image (fun i => (pair v.1 (v.2.1 i)).val) :=
        Finset.image_congr (fun i _ => hOrderedPair v i)
      _ = univ.image (fun i => (pair v.1 i).val) :=
        image_univ_perm (fun i : Fin 10 => (pair v.1 i).val) v.2.1
      _ = _ := pick_image v.1.val (hSize v.1.val v.1.property)
  have hOrder : Function.Injective order := by
    rintro ⟨v, p⟩ ⟨w, q⟩ h
    have hvw : v = w := by
      apply Subtype.ext
      exact (hOrderedRead (v, p)).symm.trans
        ((congrArg (fun f => univ.image (rowPair f)) h).trans (hOrderedRead (w, q)))
    subst w
    have hpq (i : Fin 10) : p.1 i = q.1 i := by
      apply hPairInj v
      exact (hOrderedPair (v, p) i).symm.trans
        ((congrArg (fun f => rowPair f i) h).trans (hOrderedPair (v, q) i))
    refine Prod.ext rfl (Prod.ext (Equiv.ext hpq) ?_)
    funext i
    apply Equiv.ext
    intro j
    apply hLabelInj v (p.1 i)
    have he := congrFun h (i, j)
    change label v (p.1 i, p.2 i j) = label v (q.1 i, q.2 i j) at he
    rwa [← hpq i] at he
  have hFiber (v : ↥rows) (a : A) :
      Fintype.card {s // label v s = a} = rowMultiplicity v.val a := by
    calc
      _ = ∑ s : RowSlot, (if label v s = a then (1 : ℕ) else 0) := by
        simp only [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
      _ = ∑ i : Fin 10, ∑ j : Fin 2, (if label v (i, j) = a then 1 else 0) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ i : Fin 10, (if a ∈ (pair v i).val then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          _ = ∑ b ∈ rowPair (label v) i, (if b = a then (1 : ℕ) else 0) := by
            rw [rowPair, Finset.sum_image (fun j _ j' _ h => hLabelInj v i h)]
          _ = _ := by rw [hPair]; simp
      _ = ∑ p ∈ univ.image (fun i : Fin 10 => (pair v i).val), (if a ∈ p then 1 else 0) := by
        rw [Finset.sum_image (fun i _ j _ h => hPairInj v h)]
      _ = ∑ p ∈ v.val, (if a ∈ p then 1 else 0) :=
        congrArg (fun s : Finset (Finset A) => ∑ p ∈ s, if a ∈ p then 1 else 0)
          (pick_image v.val (hSize v.val v.property))
      _ = _ := by simp only [rowMultiplicity, Finset.sum_boole, Nat.cast_id]
  have hCount (v : ↥rows × RowOrdering) (a : A) :
      Fintype.card {c // copyColor paired free c = a} = Fintype.card {s // order v s = a} := by
    rw [hCopies, ← hMultiplicity v.1.val v.1.property, ← hFiber]
    exact Fintype.card_congr (Equiv.subtypeEquiv (rowReorder v.2) (fun _ => Iff.rfl)).symm
  let base (v : ↥rows × RowOrdering) : Copy ≃ RowSlot :=
    colorEquiv (copyColor paired free) (order v) (hCount v)
  let encode (v : (↥rows × RowOrdering) × CopySwap) : Copy ≃ RowSlot :=
    (swapCopies v.2).trans (base v.1)
  have hColor (v : (↥rows × RowOrdering) × CopySwap) (c : Copy) :
      order v.1 (encode v c) = copyColor paired free c :=
    (colorEquiv_preserves _ _ _ (swapCopies v.2 c)).trans (swapCopies_preserves_color _ _ _ _)
  have hInj : Function.Injective encode := by
    rintro ⟨v, p⟩ ⟨w, q⟩ h
    have hvw : v = w := by
      apply hOrder
      funext s
      obtain ⟨c, rfl⟩ := (encode (v, p)).surjective s
      have hc := (hColor (v, p) c).trans (hColor (w, q) c).symm
      rwa [← h] at hc
    subst w
    refine Prod.ext rfl (swapCopies_injective ?_)
    apply Equiv.ext
    intro c
    exact (base v).injective (congrArg (fun e : Copy ≃ RowSlot => e c) h)
  refine ⟨copyColor paired free, ⟨encode, hInj⟩, hCopies, ?_⟩
  intro u i
  have hReadSlot (s : RowSlot) : (copyColor paired free ∘ (encode u).symm) s = order u.1 s := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (hColor u ((encode u).symm s)).symm
  have hReadPair : rowPair (copyColor paired free ∘ (encode u).symm) i =
      (pair u.1.1 (u.1.2.1 i)).val :=
    (Finset.image_congr (fun j _ => hReadSlot (i, j))).trans (hOrderedPair u.1 i)
  constructor
  · change rowPair (copyColor paired free ∘ (encode u).symm) i ∈ u.1.1.val
    rw [hReadPair]
    exact (pair u.1.1 (u.1.2.1 i)).property
  · intro j k h
    change (copyColor paired free ∘ (encode u).symm) (i, j) =
      (copyColor paired free ∘ (encode u).symm) (i, k) at h
    apply (u.1.2.2 i).injective
    apply hLabelInj u.1.1 (u.1.2.1 i)
    exact (hReadSlot (i, j)).symm.trans (h.trans (hReadSlot (i, k)))

omit [Fintype A] [DecidableEq A] in
private theorem rowRecord_card (rows : Finset (Finset (Finset A))) :
    Fintype.card (RowRecord rows) = rows.card * (Nat.factorial 10 * 2 ^ 18) := by
  have hFactor : Fintype.card RowOrdering * Fintype.card CopySwap = Nat.factorial 10 * 2 ^ 18 := by
    norm_num [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Nat.factorial]
  change Fintype.card ((↥rows × RowOrdering) × CopySwap) = _
  rw [Fintype.card_prod, Fintype.card_prod, mul_assoc, Fintype.card_coe, hFactor]

/-- Order the ten distinct pairs, order their labels and distinguish the
copies of eight repeated labels. Each row accounts for at least
10! * 2^18 different bijections of twenty positions. -/
theorem residual_rows_card_le
    (rows : Finset (Finset (Finset A))) (d : A → ℕ)
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hSize : ∀ v ∈ rows, v.card = 10)
    (hPairs : ∀ v ∈ rows, ∀ p ∈ v, p.card = 2)
    (hMultiplicity : ∀ v ∈ rows, ∀ a, rowMultiplicity v a = d a) :
    rows.card ≤ 2557535 := by
  classical
  obtain ⟨_, e, _⟩ := exists_residual_row_encoding rows d hSum hEight hSize hPairs hMultiplicity
  have h := Fintype.card_le_of_injective e e.injective
  have hTotal : Fintype.card (Copy ≃ RowSlot) = Nat.factorial 20 := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (α := Copy) (β := RowSlot) (by simp))]
    simp
  rw [rowRecord_card, hTotal] at h
  have hDiv : Nat.factorial 20 / (Nat.factorial 10 * 2 ^ 18) = 2557535 := by
    norm_num [Nat.factorial]
  have hRows := (Nat.le_div_iff_mul_le (by positivity)).mpr h
  simpa only [hDiv] using hRows

private def rowSlotOrder : List RowSlot :=
  (List.finRange 10).flatMap (fun i => [(i, 0), (i, 1)])

private theorem mem_rowSlotOrder (s : RowSlot) : s ∈ rowSlotOrder := by
  obtain ⟨i, j⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> simp

private theorem rowSlotOrder_nodup : rowSlotOrder.Nodup := by
  unfold rowSlotOrder
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, (List.nodup_finRange 10).imp ?_⟩
  intro i j hij s hi hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with h | h <;> exact hij (congrArg Prod.fst h)

private theorem residual_rows_card_mul_le_of_group_cap
    (rows : Finset (Finset (Finset A))) (d : A → ℕ) (group : A → Fin 7) (cap : ℕ → ℕ)
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hSize : ∀ v ∈ rows, v.card = 10)
    (hPairs : ∀ v ∈ rows, ∀ p ∈ v, p.card = 2)
    (hMultiplicity : ∀ v ∈ rows, ∀ a, rowMultiplicity v a = d a)
    (hGroups : ∀ v ∈ rows, ∀ p ∈ v, ∀ a ∈ p, ∀ b ∈ p, a ≠ b → group a ≠ group b)
    (hCap : ∀ color : Copy → A, (∀ a, Fintype.card {c // color c = a} = d a) →
      ∀ t : Finset Copy, (separatedPairs t (group ∘ color)).card ≤ cap t.card) :
    rows.card * (Nat.factorial 10 * 2 ^ 18) ≤ placementCapWith cap 0 10 := by
  classical
  obtain ⟨color, code, hCopies, hRead⟩ :=
    exists_residual_row_encoding rows d hSum hEight hSize hPairs hMultiplicity
  let place (u : RowRecord rows) := rowSlotOrder.map (code u).symm
  have hInjective : Function.Injective place := by
    intro u v h
    apply code.injective
    have he : (code u).symm = (code v).symm := by
      apply Equiv.ext
      intro s
      exact List.map_inj_left.mp h s (mem_rowSlotOrder s)
    exact congrArg Equiv.symm he
  let placements := (univ : Finset (RowRecord rows)).image place
  let block := group ∘ color
  have hValid : ∀ l ∈ placements, l.Nodup ∧ l.toFinset = (univ : Finset Copy) ∧
      separatedPrefix block 10 l := by
    intro l hl
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨rowSlotOrder_nodup.map (code u).symm.injective, ?_, ?_⟩
    · ext c
      simp only [mem_univ, iff_true, List.mem_toFinset, place]
      exact List.mem_map.mpr ⟨code u c, mem_rowSlotOrder _, (code u).symm_apply_apply c⟩
    · have hSep (i : Fin 10) :
          block ((code u).symm (i, 0)) ≠ block ((code u).symm (i, 1)) := by
        let f := color ∘ (code u).symm
        have hp := (hRead u i).1
        have hMem (j : Fin 2) : f (i, j) ∈ rowPair f i :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hd : f (i, 0) ≠ f (i, 1) := fun h =>
          (show (0 : Fin 2) ≠ 1 by decide) ((hRead u i).2 h)
        exact hGroups u.1.1.val u.1.1.property (rowPair f i) hp _ (hMem 0) _ (hMem 1) hd
      have h := separatedPrefix_flatMap block (List.finRange 10)
        (fun i j => (code u).symm (i, j)) [] (fun i _ => hSep i)
      simpa only [place, rowSlotOrder, List.map_flatMap, List.map_cons, List.map_nil,
        List.length_finRange, List.append_nil] using h
  have hSizeEq : placements.card = Fintype.card (RowRecord rows) := by
    simp [placements, Finset.card_image_of_injective _ hInjective]
  have h := card_le_placementCapWith block cap (hCap color hCopies) 10 0
    (univ : Finset Copy) placements (by simp) hValid
  rwa [hSizeEq, rowRecord_card] at h

/-- A residual row with its two labels in different fan groups has a
smaller capacity than a row of arbitrary pairs. -/
theorem residual_rows_card_le_of_groups
    (rows : Finset (Finset (Finset A))) (d : A → ℕ) (group : A → Fin 7)
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hSize : ∀ v ∈ rows, v.card = 10)
    (hPairs : ∀ v ∈ rows, ∀ p ∈ v, p.card = 2)
    (hMultiplicity : ∀ v ∈ rows, ∀ a, rowMultiplicity v a = d a)
    (hGroups : ∀ v ∈ rows, ∀ p ∈ v, ∀ a ∈ p, ∀ b ∈ p, a ≠ b → group a ≠ group b) :
    rows.card ≤ 1447982 := by
  have h := residual_rows_card_mul_le_of_group_cap rows d group (balancedPairCap 7)
    hSum hEight hSize hPairs hMultiplicity hGroups
    (fun color _ t => separatedPairs_card_le_balanced t (group ∘ color))
  have hDiv : placementCapWith (balancedPairCap 7) 0 10 / (Nat.factorial 10 * 2 ^ 18) = 1447982 := by
    norm_num [placementCapWith, balancedPairCap, Nat.factorial]
  have hRows := (Nat.le_div_iff_mul_le (by positivity)).mpr h
  simpa only [hDiv] using hRows

/-- Two fan groups of multiplicity at most one reduce the residual row count. -/
theorem residual_rows_card_le_of_small_groups
    (rows : Finset (Finset (Finset A))) (d : A → ℕ) (group : A → Fin 7) (small : Finset (Fin 7))
    (hSum : (∑ a, d a) = 20)
    (hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card)
    (hSize : ∀ v ∈ rows, v.card = 10)
    (hPairs : ∀ v ∈ rows, ∀ p ∈ v, p.card = 2)
    (hMultiplicity : ∀ v ∈ rows, ∀ a, rowMultiplicity v a = d a)
    (hGroups : ∀ v ∈ rows, ∀ p ∈ v, ∀ a ∈ p, ∀ b ∈ p, a ≠ b → group a ≠ group b)
    (hTwo : small.card = 2)
    (hSmall : ∀ i ∈ small, (∑ a ∈ univ.filter (fun a => group a = i), d a) ≤ 1) :
    rows.card ≤ 1317716 := by
  classical
  have hCap (color : Copy → A) (hCopies : ∀ a, Fintype.card {c // color c = a} = d a)
      (t : Finset Copy) : (separatedPairs t (group ∘ color)).card ≤ pairCapWithSmallGroups 7 2 t.card := by
    have hBound (i : Fin 7) (hi : i ∈ small) :
        (t.filter (fun c => (group ∘ color) c = i)).card ≤ 1 := by
      change (t.filter (fun c => group (color c) = i)).card ≤ 1
      rw [Finset.card_eq_sum_card_fiberwise (f := color)
        (s := t.filter (fun c => group (color c) = i)) (t := univ.filter (fun a => group a = i))
        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)]
      refine (Finset.sum_le_sum fun a _ => ?_).trans (hSmall i hi)
      rw [← hCopies a, Fintype.card_subtype]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    simpa only [hTwo] using separatedPairs_card_le_of_small_groups t (group ∘ color) small hBound
  have h := residual_rows_card_mul_le_of_group_cap rows d group (pairCapWithSmallGroups 7 2)
    hSum hEight hSize hPairs hMultiplicity hGroups hCap
  have hDiv : placementCapWith (pairCapWithSmallGroups 7 2) 0 10 /
      (Nat.factorial 10 * 2 ^ 18) = 1317716 := by
    norm_num [placementCapWith, pairCapWithSmallGroups, Nat.factorial]
  have hRows := (Nat.le_div_iff_mul_le (by positivity)).mpr h
  simpa only [hDiv] using hRows

end ResidualRows

end

end FloodAsymmetrySlotCode
end

section

/-!
# Local triangle data in the count of asymmetric Conway graphs

The exterior vertices are labelled by their two common neighbours with the
root. Each exterior vertex has ten neighbours with disjoint labels, paired
by the triangles through that vertex. Each remaining fan label occurs at
most twice among these ten neighbours.
-/

namespace FloodAsymmetryCount

open Finset FloodGraphFoundation

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two fan labels on an exterior vertex. -/
theorem exterior_label_card (h : G.IsSRGWith 99 14 1 2)
    {z x : V} (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    (commons G z x).card = 2 := by
  rw [commons_card, h.of_not_adj hzx hNot]

/-- The fan labels determine an exterior vertex uniquely. -/
theorem exterior_label_injective (h : G.IsSRGWith 99 14 1 2) (z : V) :
    Set.InjOn (fun x => commons G z x) {x | z ≠ x ∧ ¬ G.Adj z x} := by
  intro x hx y hy hSame
  change commons G z x = commons G z y at hSame
  change z ≠ x ∧ ¬ G.Adj z x at hx
  change z ≠ y ∧ ¬ G.Adj z y at hy
  obtain ⟨a, b, hab, hLabel⟩ :=
    Finset.card_eq_two.mp (exterior_label_card G h hx.1 hx.2)
  have ha : a ∈ commons G z x := by simp [hLabel]
  have hb : b ∈ commons G z x := by simp [hLabel]
  have hza := ((mem_commons G).mp ha).1
  have hxa := ((mem_commons G).mp ha).2
  have hzb := ((mem_commons G).mp hb).1
  have hxb := ((mem_commons G).mp hb).2
  have hNAdj : ¬ G.Adj a b := fun hAdj => hx.1
    (adjacent_common_unique G h hAdj hza.symm hzb.symm hxa.symm hxb.symm)
  have hSub : ({z, x} : Finset V) ⊆ commons G a b := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem_commons G).mpr ⟨hza.symm, hzb.symm⟩
    · exact (mem_commons G).mpr ⟨hxa.symm, hxb.symm⟩
  have hPair : ({z, x} : Finset V) = commons G a b :=
    Finset.eq_of_subset_of_card_le hSub (by
      rw [commons_card, h.of_not_adj hab hNAdj, Finset.card_pair hx.1])
  rw [hSame] at ha hb
  have hY : y ∈ commons G a b :=
    (mem_commons G).mpr ⟨((mem_commons G).mp ha).2.symm,
      ((mem_commons G).mp hb).2.symm⟩
  simp only [← hPair, Finset.mem_insert, Finset.mem_singleton] at hY
  exact (hY.resolve_left hy.1.symm).symm

/-- Each fan label on an exterior vertex gives exactly one neighbour
sharing that label in the exterior. -/
theorem existsUnique_shared_label_neighbor (h : G.IsSRGWith 99 14 1 2)
    {z x a : V} (hzx : z ≠ x) (hza : G.Adj z a) (hxa : G.Adj x a) :
    ∃! y, G.Adj x y ∧ ¬ G.Adj z y ∧ G.Adj a y := by
  obtain ⟨y, hy, hUnique⟩ := local_matching G h hxa
  have hzy : ¬ G.Adj z y := by
    intro hzy
    exact hzx (adjacent_common_unique G h hy.2 hza.symm hzy.symm hxa.symm hy.1.symm)
  exact ⟨y, ⟨hy.1, hzy, hy.2⟩, fun w hw => hUnique w ⟨hw.1, hw.2.2⟩⟩

/-- An exterior edge participates in the count if its endpoint labels are
disjoint. -/
def residualNeighbors (z x : V) : Finset V :=
  (G.neighborFinset x).filter
    (fun y => ¬ G.Adj z y ∧ Disjoint (commons G z x) (commons G z y))

theorem mem_residualNeighbors {z x y : V} :
    y ∈ residualNeighbors G z x ↔
      G.Adj x y ∧ ¬ G.Adj z y ∧ Disjoint (commons G z x) (commons G z y) := by
  simp [residualNeighbors]

/-- The other four neighbours are the two fan vertices and one exterior
neighbour carrying each of their labels. -/
theorem residualNeighbors_card (h : G.IsSRGWith 99 14 1 2)
    {z x : V} (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    (residualNeighbors G z x).card = 10 := by
  obtain ⟨a, b, hab, hLabel⟩ :=
    Finset.card_eq_two.mp (exterior_label_card G h hzx hNot)
  have ha : G.Adj z a ∧ G.Adj x a := (mem_commons G).mp (by simp [hLabel])
  have hb : G.Adj z b ∧ G.Adj x b := (mem_commons G).mp (by simp [hLabel])
  obtain ⟨p, hp, hpUnique⟩ := existsUnique_shared_label_neighbor G h hzx ha.1 ha.2
  obtain ⟨q, hq, hqUnique⟩ := existsUnique_shared_label_neighbor G h hzx hb.1 hb.2
  have hpq : p ≠ q := by
    intro heq
    subst q
    exact hab (adjacent_common_unique G h hp.1 ha.2 hp.2.2.symm hb.2 hq.2.2.symm)
  have hDisjoint (y : V) : Disjoint (commons G z x) (commons G z y) ↔
      ¬ G.Adj y a ∧ ¬ G.Adj y b := by
    rw [hLabel, Finset.disjoint_left]
    simp [mem_commons, ha.1, hb.1]
  have hNeighbors : G.neighborFinset x = residualNeighbors G z x ∪ ({a, b} ∪ {p, q}) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_residualNeighbors]
    constructor
    · intro hxy
      by_cases hzy : G.Adj z y
      · exact Or.inr (Or.inl (hLabel ▸ (mem_commons G).mpr ⟨hzy, hxy⟩))
      · by_cases hDis : Disjoint (commons G z x) (commons G z y)
        · exact Or.inl ⟨hxy, hzy, hDis⟩
        · have hShare : G.Adj y a ∨ G.Adj y b := by
            have hNeither := mt (hDisjoint y).mpr hDis
            tauto
          rcases hShare with hya | hyb
          · exact Or.inr (Or.inr (Finset.mem_insert.mpr
              (Or.inl (hpUnique y ⟨hxy, hzy, hya.symm⟩))))
          · exact Or.inr (Or.inr (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (hqUnique y ⟨hxy, hzy, hyb.symm⟩)))))
    · rintro (⟨hxy, _, _⟩ | hFan | hShared)
      · exact hxy
      · exact ((mem_commons G).mp (hLabel.symm ▸ hFan)).2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hShared
        rcases hShared with rfl | rfl
        · exact hp.1
        · exact hq.1
  have hFour : Disjoint ({a, b} : Finset V) {p, q} := by
    rw [Finset.disjoint_left]
    intro y hy hShared
    have hFan := ((mem_commons G).mp (hLabel.symm ▸ hy)).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hShared
    rcases hShared with rfl | rfl
    · exact hp.2.1 hFan
    · exact hq.2.1 hFan
  have hRest : Disjoint (residualNeighbors G z x) ({a, b} ∪ {p, q}) := by
    rw [Finset.disjoint_left]
    intro y hy hFour
    obtain ⟨_, hzy, hDis⟩ := (mem_residualNeighbors G).mp hy
    rcases Finset.mem_union.mp hFour with hFan | hShared
    · exact hzy ((mem_commons G).mp (hLabel.symm ▸ hFan)).1
    · have hNeither := (hDisjoint y).mp hDis
      simp only [Finset.mem_insert, Finset.mem_singleton] at hShared
      rcases hShared with rfl | rfl
      · exact hNeither.1 hp.2.2.symm
      · exact hNeither.2 hq.2.2.symm
  have hCard : (G.neighborFinset x).card = 14 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
  rw [hNeighbors, Finset.card_union_of_disjoint hRest, Finset.card_union_of_disjoint hFour,
    Finset.card_pair hab, Finset.card_pair hpq] at hCard
  omega

/-- An exterior triangle cannot have a common fan label on any edge. -/
theorem triangle_edge_labels_disjoint (h : G.IsSRGWith 99 14 1 2)
    {z x y w : V} (hxy : G.Adj x y) (hxw : G.Adj x w) (hyw : G.Adj y w)
    (hzw : ¬ G.Adj z w) :
    Disjoint (commons G z x) (commons G z y) := by
  rw [Finset.disjoint_left]
  intro a hxa hya
  have hw : w = a := adjacent_common_unique G h hxy hxw hyw
    ((mem_commons G).mp hxa).2 ((mem_commons G).mp hya).2
  exact hzw (hw ▸ ((mem_commons G).mp hxa).1)

/-- A disjoint-label edge from an exterior vertex has an exterior triangle
witness. The endpoints' root labels exclude an inner common neighbour. -/
theorem adj_iff_exterior_triangle_of_disjoint (h : G.IsSRGWith 99 14 1 2)
    {z x y : V} (hx : ¬ G.Adj z x)
    (hDisjoint : Disjoint (commons G z x) (commons G z y)) :
    G.Adj x y ↔
      ∃ w, z ≠ w ∧ ¬ G.Adj z w ∧ G.Adj x y ∧ G.Adj x w ∧ G.Adj y w := by
  constructor
  · intro hxy
    obtain ⟨w, hw, _⟩ := local_matching G h hxy
    refine ⟨w, fun hEq => hx (hEq ▸ hw.1.symm), ?_, hxy, hw.1, hw.2⟩
    intro hzw
    exact Finset.disjoint_left.mp hDisjoint ((mem_commons G).mpr ⟨hzw, hw.1⟩)
      ((mem_commons G).mpr ⟨hzw, hw.2⟩)
  · rintro ⟨_, _, _, hxy, _, _⟩
    exact hxy

/-- The adjacency entries incident with the root and its neighbours
determine all exterior labels. -/
theorem commons_eq_of_agreeNearRoot (H : SimpleGraph V) [DecidableRel H.Adj] (z : V)
    (hKnown : ∀ x y, z = x ∨ z = y ∨ G.Adj z x ∨ G.Adj z y → (G.Adj x y ↔ H.Adj x y))
    (x : V) : commons G z x = commons H z x := by
  have hFan (a : V) : G.Adj z a ↔ H.Adj z a := hKnown z a (Or.inl rfl)
  ext a
  simp only [mem_commons]
  constructor
  · rintro ⟨hza, hxa⟩
    exact ⟨(hFan a).mp hza, (hKnown x a (Or.inr (Or.inr (Or.inr hza)))).mp hxa⟩
  · rintro ⟨hza, hxa⟩
    have hzaG := (hFan a).mpr hza
    exact ⟨hzaG, (hKnown x a (Or.inr (Or.inr (Or.inr hzaG)))).mpr hxa⟩

/-- The fixed root neighbourhood, the same-label exterior edges, and the
exterior triangles determine a strongly regular graph uniquely. -/
theorem graph_eq_of_rooted_triangles (H : SimpleGraph V) [DecidableRel H.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hH : H.IsSRGWith 99 14 1 2) (z : V)
    (hKnown : ∀ x y, z = x ∨ z = y ∨ G.Adj z x ∨ G.Adj z y → (G.Adj x y ↔ H.Adj x y))
    (hShared : ∀ x y, z ≠ x → ¬ G.Adj z x → z ≠ y → ¬ G.Adj z y →
      ¬ Disjoint (commons G z x) (commons G z y) → (G.Adj x y ↔ H.Adj x y))
    (hTriangles : ∀ x y w, z ≠ x → ¬ G.Adj z x → z ≠ y → ¬ G.Adj z y →
      z ≠ w → ¬ G.Adj z w →
        (G.Adj x y ∧ G.Adj x w ∧ G.Adj y w ↔ H.Adj x y ∧ H.Adj x w ∧ H.Adj y w)) :
    G = H := by
  have hFan (a : V) : G.Adj z a ↔ H.Adj z a := hKnown z a (Or.inl rfl)
  have hLabels := commons_eq_of_agreeNearRoot G H z hKnown
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases hNear : z = x ∨ z = y ∨ G.Adj z x ∨ G.Adj z y
  · exact hKnown x y hNear
  obtain ⟨hZX, hZY, hGX, hGY⟩ := by simpa only [not_or] using hNear
  by_cases hDis : Disjoint (commons G z x) (commons G z y)
  · have hHX : ¬ H.Adj z x := fun hx => hGX ((hFan x).mpr hx)
    have hDisH : Disjoint (commons H z x) (commons H z y) := by
      rwa [← hLabels x, ← hLabels y]
    rw [adj_iff_exterior_triangle_of_disjoint G hG hGX hDis,
      adj_iff_exterior_triangle_of_disjoint H hH hHX hDisH]
    refine exists_congr fun w => ?_
    constructor
    · rintro ⟨hZW, hGW, hGTriangle⟩
      exact ⟨hZW, fun hw => hGW ((hFan w).mpr hw),
        (hTriangles x y w hZX hGX hZY hGY hZW hGW).mp hGTriangle⟩
    · rintro ⟨hZW, hHW, hHTriangle⟩
      have hGW : ¬ G.Adj z w := fun hw => hHW ((hFan w).mp hw)
      exact ⟨hZW, hGW, (hTriangles x y w hZX hGX hZY hGY hZW hGW).mpr hHTriangle⟩
  · exact hShared x y hZX hGX hZY hGY hDis

/-- The ten neighbours remaining in the count induce a perfect matching. -/
theorem residualNeighbors_matching (h : G.IsSRGWith 99 14 1 2)
    {z x y : V} (hy : y ∈ residualNeighbors G z x) :
    ∃! w, w ∈ residualNeighbors G z x ∧ G.Adj y w := by
  obtain ⟨hxy, hzy, hLabels⟩ := (mem_residualNeighbors G).mp hy
  obtain ⟨w, hw, hUnique⟩ := local_matching G h hxy
  have hzw : ¬ G.Adj z w := by
    intro hz
    exact Finset.disjoint_left.mp hLabels ((mem_commons G).mpr ⟨hz, hw.1⟩)
      ((mem_commons G).mpr ⟨hz, hw.2⟩)
  have hDis := triangle_edge_labels_disjoint G h hw.1 hxy hw.2.symm hzy
  refine ⟨w, ⟨(mem_residualNeighbors G).mpr ⟨hw.1, hzw, hDis⟩, hw.2⟩, ?_⟩
  intro u hu
  exact hUnique u ⟨((mem_residualNeighbors G).mp hu.1).1, hu.2⟩

/-- The residual multiplicity of a fan label is determined by the common
neighbour count and the already known neighbours in the complementary part. -/
theorem residualNeighbors_label_degree_add_known (h : G.IsSRGWith 99 14 1 2)
    {z x a : V} (hNot : ¬ G.Adj z x) (hza : G.Adj z a) :
    ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card +
      ((G.neighborFinset x \ residualNeighbors G z x).filter (G.Adj a)).card =
      if G.Adj x a then 1 else 2 := by
  let S := residualNeighbors G z x
  have hResidual : S.filter (fun y => a ∈ commons G z y) = commons G x a ∩ S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, mem_commons]
    constructor
    · rintro ⟨hy, _, hya⟩
      exact ⟨⟨((mem_residualNeighbors G).mp hy).1, hya.symm⟩, hy⟩
    · rintro ⟨⟨_, hay⟩, hy⟩
      exact ⟨hy, hza, hay.symm⟩
  have hKnown : ((G.neighborFinset x \ S).filter (G.Adj a)) = commons G x a \ S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_commons]
    tauto
  change (S.filter _).card + ((G.neighborFinset x \ S).filter _).card = _
  rw [hResidual, hKnown, Finset.card_inter_add_card_sdiff, commons_card]
  split_ifs with hea
  · exact h.of_adj x a hea
  · exact h.of_not_adj (fun heq => hNot (heq ▸ hza)) hea

/-- With the root data and the same-label exterior edges fixed, all
residual label multiplicities at an exterior vertex are fixed. -/
theorem residual_label_degree_eq_of_shared_edges (H : SimpleGraph V) [DecidableRel H.Adj]
    (hG : G.IsSRGWith 99 14 1 2) (hH : H.IsSRGWith 99 14 1 2) {z x : V}
    (hzx : z ≠ x) (hOutside : ¬ G.Adj z x)
    (hKnown : ∀ u v, z = u ∨ z = v ∨ G.Adj z u ∨ G.Adj z v → (G.Adj u v ↔ H.Adj u v))
    (hShared : ∀ u v, z ≠ u → ¬ G.Adj z u → z ≠ v → ¬ G.Adj z v →
      ¬ Disjoint (commons G z u) (commons G z v) → (G.Adj u v ↔ H.Adj u v))
    (a : V) :
    ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card =
      ((residualNeighbors H z x).filter (fun y => a ∈ commons H z y)).card := by
  have hFan (y : V) : G.Adj z y ↔ H.Adj z y := hKnown z y (Or.inl rfl)
  have hLabels := commons_eq_of_agreeNearRoot G H z hKnown
  have hComp : G.neighborFinset x \ residualNeighbors G z x =
      H.neighborFinset x \ residualNeighbors H z x := by
    ext y
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_residualNeighbors,
      ← hFan y, ← hLabels x, ← hLabels y]
    by_cases hNear : z = y ∨ G.Adj z y
    · have hxy := hKnown x y (hNear.elim (fun he => Or.inr (Or.inl he))
        (fun ha => Or.inr (Or.inr (Or.inr ha))))
      tauto
    · obtain ⟨hzy, hy⟩ := not_or.mp hNear
      by_cases hDisjoint : Disjoint (commons G z x) (commons G z y)
      · tauto
      · have hxy := hShared x y hzx hOutside hzy hy hDisjoint
        tauto
  by_cases ha : G.Adj z a
  · have haH := (hFan a).mp ha
    have hNotH : ¬ H.Adj z x := fun ha => hOutside ((hFan x).mpr ha)
    have hKnownFilter : ((G.neighborFinset x \ residualNeighbors G z x).filter (G.Adj a)) =
        ((H.neighborFinset x \ residualNeighbors H z x).filter (H.Adj a)) := by
      rw [hComp]
      ext y
      simp only [Finset.mem_filter, hKnown a y (Or.inr (Or.inr (Or.inl ha)))]
    have hCommon :
        (if G.Adj x a then (1 : ℕ) else 2) = if H.Adj x a then 1 else 2 := by
      simp [hKnown x a (Or.inr (Or.inr (Or.inr ha)))]
    have hLeft := residualNeighbors_label_degree_add_known G hG hOutside ha
    have hRight := residualNeighbors_label_degree_add_known H hH hNotH haH
    rw [hKnownFilter, hCommon] at hLeft
    exact Nat.add_right_cancel (hLeft.trans hRight.symm)
  · have haH : ¬ H.Adj z a := fun hay => ha ((hFan a).mpr hay)
    simp [mem_commons, ha, haH]

/-- At most two neighbour labels in a residual row can use any given fan
vertex. Labels of the centre cannot occur at all by disjointness. -/
theorem residualNeighbors_label_degree_le_two (h : G.IsSRGWith 99 14 1 2)
    {z x a : V} (hNot : ¬ G.Adj z x) (hza : G.Adj z a) :
    ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card ≤ 2 := by
  have hCount := residualNeighbors_label_degree_add_known G h hNot hza
  split_ifs at hCount <;> omega

/-- A disjoint residual label must be in the fan and absent from the centre. -/
theorem residualNeighbors_label_degree_eq_zero {z x a : V}
    (h : ¬ G.Adj z a ∨ G.Adj x a) :
    ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy, ha⟩ := Finset.mem_filter.mp hy
  have hza := ((mem_commons G).mp ha).1
  rcases h with hNot | hxa
  · exact hNot hza
  · exact Finset.disjoint_left.mp ((mem_residualNeighbors G).mp hy).2.2
      ((mem_commons G).mpr ⟨hza, hxa⟩) ha

/-- A fan label adjacent to one of the centre's labels occurs at most once
in the residual row. The centre's label is already a common neighbour. -/
theorem residualNeighbors_label_degree_le_one_of_fan_edge (h : G.IsSRGWith 99 14 1 2)
    {z x a b : V} (hNot : ¬ G.Adj z x) (ha : a ∈ commons G z x)
    (hzb : G.Adj z b) (hab : G.Adj a b) :
    ((residualNeighbors G z x).filter (fun y => b ∈ commons G z y)).card ≤ 1 := by
  obtain ⟨hza, hxa⟩ := (mem_commons G).mp ha
  have hKnown : a ∈ (G.neighborFinset x \ residualNeighbors G z x).filter (G.Adj b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(SimpleGraph.mem_neighborFinset G x a).mpr hxa,
        fun h => ((mem_residualNeighbors G).mp h).2.1 hza⟩, hab.symm⟩
  have hPos := Finset.card_pos.mpr ⟨a, hKnown⟩
  have hCount := residualNeighbors_label_degree_add_known G h hNot hzb
  split_ifs at hCount <;> omega

/-- In an exterior triangle, the two residual neighbours of the centre
have disjoint fan labels. -/
theorem residualNeighbors_edge_disjoint_labels (h : G.IsSRGWith 99 14 1 2)
    {z x y w : V} (hNot : ¬ G.Adj z x)
    (hy : y ∈ residualNeighbors G z x) (hw : w ∈ residualNeighbors G z x)
    (hyw : G.Adj y w) : Disjoint (commons G z y) (commons G z w) :=
  triangle_edge_labels_disjoint G h hyw ((mem_residualNeighbors G).mp hy).1.symm
    ((mem_residualNeighbors G).mp hw).1.symm hNot

/-- A residual row has twenty label occurrences. -/
theorem sum_residual_label_degrees (h : G.IsSRGWith 99 14 1 2)
    {z x : V} (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    (∑ a : V, ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card) = 20 := by
  let R := residualNeighbors G z x
  calc
    _ = ∑ a : V, ∑ y ∈ R, (if a ∈ commons G z y then 1 else 0) := by
      simp only [R, Finset.sum_boole, Nat.cast_id]
    _ = ∑ y ∈ R, ∑ a : V, (if a ∈ commons G z y then 1 else 0) := Finset.sum_comm
    _ = ∑ _ ∈ R, (2 : ℕ) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      obtain ⟨hxy, hzy, _⟩ := (mem_residualNeighbors G).mp hy
      have hz : z ≠ y := fun he => hNot (he ▸ hxy.symm)
      rw [Finset.sum_boole]
      have hSet : (Finset.univ.filter (fun a => a ∈ commons G z y)) = commons G z y := by
        ext a
        simp
      rw [hSet]
      exact exterior_label_card G h hz hzy
    _ = 20 := by simp [R, residualNeighbors_card G h hzx hNot]

/-- The twenty label incidences among the ten residual neighbours use at
most twelve fan labels. At least eight of those labels occur twice. -/
theorem eight_le_card_residual_double_labels (h : G.IsSRGWith 99 14 1 2)
    {z x : V} (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    8 ≤ ((G.neighborFinset z \ commons G z x).filter (fun a =>
      ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card = 2)).card := by
  let Y := residualNeighbors G z x
  let fan := G.neighborFinset z \ commons G z x
  let degree (a : V) := (Y.filter (fun y => a ∈ commons G z y)).card
  have hSub : commons G z x ⊆ G.neighborFinset z := by
    intro a ha
    simpa only [SimpleGraph.mem_neighborFinset] using ((mem_commons G).mp ha).1
  have hFan : fan.card = 12 := by
    dsimp [fan]
    rw [Finset.card_sdiff_of_subset hSub, SimpleGraph.card_neighborFinset_eq_degree,
      h.regular z, exterior_label_card G h hzx hNot]
  have hDeg (a : V) (ha : a ∈ fan) : degree a ≤ 2 :=
    residualNeighbors_label_degree_le_two G h hNot
      (by simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp ha).1)
  have hCol (y : V) (hy : y ∈ Y) : (fan.filter (fun a => a ∈ commons G z y)).card = 2 := by
    obtain ⟨hxy, hzy, hDis⟩ := (mem_residualNeighbors G).mp hy
    have hYne : z ≠ y := fun he => hNot (he ▸ hxy.symm)
    have hFilter : fan.filter (fun a => a ∈ commons G z y) = commons G z y := by
      ext a
      refine ⟨fun ha => (Finset.mem_filter.mp ha).2, ?_⟩
      intro ha
      have hza : a ∈ G.neighborFinset z := by
        simpa only [SimpleGraph.mem_neighborFinset] using ((mem_commons G).mp ha).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hza, fun hax => Finset.disjoint_left.mp hDis hax ha⟩, ha⟩
    rw [hFilter, exterior_label_card G h hYne hzy]
  have hSum : (∑ a ∈ fan, degree a) = 20 := calc
    _ = ∑ a ∈ fan, ∑ y ∈ Y, (if a ∈ commons G z y then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Finset.sum_boole, degree]
    _ = ∑ y ∈ Y, ∑ a ∈ fan, (if a ∈ commons G z y then 1 else 0) := Finset.sum_comm
    _ = ∑ _ ∈ Y, (2 : ℕ) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simpa only [Finset.sum_boole, Nat.cast_id] using hCol y hy
    _ = 20 := by simp [Y, residualNeighbors_card G h hzx hNot]
  exact FloodAsymmetrySlots.eight_le_card_degree_two fan degree hFan hSum hDeg

section ResidualViews

private noncomputable def residualMate (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (y : ↥(residualNeighbors G z x)) : ↥(residualNeighbors G z x) :=
  let choice := residualNeighbors_matching G h y.property
  ⟨Classical.choose choice, (Classical.choose_spec choice).1.1⟩

private theorem residualMate_adj (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (y : ↥(residualNeighbors G z x)) : G.Adj y.val (residualMate G h y).val :=
  (Classical.choose_spec (residualNeighbors_matching G h y.property)).1.2

private theorem residualMate_involutive (h : G.IsSRGWith 99 14 1 2) {z x : V} :
    Function.Involutive (residualMate G h (z := z) (x := x)) := by
  intro y
  apply Subtype.ext
  exact ((Classical.choose_spec
    (residualNeighbors_matching G h (residualMate G h y).property)).2 y.val
      ⟨y.property, (residualMate_adj G h y).symm⟩).symm

private noncomputable def residualPair (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (y : ↥(residualNeighbors G z x)) : Finset ↥(residualNeighbors G z x) :=
  {y, residualMate G h y}

private noncomputable def residualPairs (h : G.IsSRGWith 99 14 1 2) (z x : V) :
    Finset (Finset ↥(residualNeighbors G z x)) :=
  univ.image (residualPair G h)

private theorem residualPair_eq_of_mem (h : G.IsSRGWith 99 14 1 2) {z x : V}
    {p : Finset ↥(residualNeighbors G z x)} (hp : p ∈ residualPairs G h z x)
    {y : ↥(residualNeighbors G z x)} (hy : y ∈ p) : residualPair G h y = p := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
  simp only [residualPair, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · change {residualMate G h w, residualMate G h (residualMate G h w)} = {w, residualMate G h w}
    rw [residualMate_involutive G h w, Finset.pair_comm]

private theorem residualPairs_disjoint (h : G.IsSRGWith 99 14 1 2) (z x : V) :
    (↑(residualPairs G h z x) : Set (Finset ↥(residualNeighbors G z x))).PairwiseDisjoint id := by
  intro p hp q hq hne
  change Disjoint p q
  rw [Finset.disjoint_left]
  intro y hy hqy
  exact hne ((residualPair_eq_of_mem G h hp hy).symm.trans (residualPair_eq_of_mem G h hq hqy))

private theorem residualPairs_union (h : G.IsSRGWith 99 14 1 2) (z x : V) :
    (residualPairs G h z x).biUnion id = univ := by
  ext y
  simp only [Finset.mem_univ, iff_true]
  exact Finset.mem_biUnion.mpr
    ⟨residualPair G h y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, by simp [residualPair]⟩

private theorem residualPair_card (h : G.IsSRGWith 99 14 1 2) {z x : V}
    {p : Finset ↥(residualNeighbors G z x)} (hp : p ∈ residualPairs G h z x) :
    p.card = 2 := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.card_pair (fun he =>
    (residualMate_adj G h y).ne (congrArg Subtype.val he))

private theorem residualPairs_card (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hzx : z ≠ x) (hNot : ¬ G.Adj z x) : (residualPairs G h z x).card = 5 := by
  have hAll := Finset.card_biUnion (residualPairs_disjoint G h z x)
  rw [residualPairs_union] at hAll
  have hTen : (univ : Finset ↥(residualNeighbors G z x)).card = 10 := by
    simp [residualNeighbors_card G h hzx hNot]
  rw [hTen] at hAll
  change 10 = ∑ p ∈ residualPairs G h z x, p.card at hAll
  rw [Finset.sum_const_nat (fun p hp => residualPair_card G h hp)] at hAll
  omega

private theorem residualNeighbor_exterior {z x : V} (hNot : ¬ G.Adj z x)
    (y : ↥(residualNeighbors G z x)) : z ≠ y.val ∧ ¬ G.Adj z y.val := by
  obtain ⟨hxy, hzy, _⟩ := (mem_residualNeighbors G).mp y.property
  exact ⟨fun he => hNot (he ▸ hxy.symm), hzy⟩

private def residualLabelEmbedding (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hNot : ¬ G.Adj z x) : ↥(residualNeighbors G z x) ↪ Finset V :=
  ⟨fun y => commons G z y.val, fun y w he =>
    Subtype.ext (exterior_label_injective G h z (residualNeighbor_exterior G hNot y)
      (residualNeighbor_exterior G hNot w) he)⟩

/-- The five exterior triangles through x, with the two other vertices in
each triangle written as their fan labels. -/
noncomputable def residualTriangleView (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hNot : ¬ G.Adj z x) : Finset (Finset (Finset V)) :=
  (residualPairs G h z x).image (Finset.map (residualLabelEmbedding G h hNot))

/-- A block of the local view is the pair of labels of an edge in the
residual matching. -/
theorem mem_residualTriangleView_iff (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hNot : ¬ G.Adj z x) (p : Finset (Finset V)) :
    p ∈ residualTriangleView G h hNot ↔
      ∃ y w, y ∈ residualNeighbors G z x ∧ w ∈ residualNeighbors G z x ∧
        G.Adj y w ∧ p = {commons G z y, commons G z w} := by
  unfold residualTriangleView
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨v.val, (residualMate G h v).val, v.property, (residualMate G h v).property,
      residualMate_adj G h v, ?_⟩
    simp [residualPair, residualLabelEmbedding]
  · rintro ⟨y, w, hy, hw, hadj, rfl⟩
    let v : ↥(residualNeighbors G z x) := ⟨y, hy⟩
    have hMate : (residualMate G h v).val = w :=
      ((Classical.choose_spec (residualNeighbors_matching G h v.property)).2 w ⟨hw, hadj⟩).symm
    refine Finset.mem_image.mpr ⟨residualPair G h v, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    · simp [residualPair, residualLabelEmbedding, hMate, v]

theorem residualTriangleView_shape (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    FloodAsymmetrySlotCode.ViewShape (residualTriangleView G h hNot) := by
  let label := residualLabelEmbedding G h hNot
  unfold residualTriangleView
  change FloodAsymmetrySlotCode.ViewShape ((residualPairs G h z x).image (Finset.map label))
  constructor
  · rw [Finset.card_image_of_injective _ (Finset.map_injective label)]
    exact residualPairs_card G h hzx hNot
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_map]
    exact residualPair_card G h hp
  · intro t ht p hp
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hne, hzy⟩ := residualNeighbor_exterior G hNot y
    exact exterior_label_card G h hne hzy
  · intro t ht p hp q hq hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hq
    have hPair := residualPair_eq_of_mem G h hu hy
    rw [← hPair] at hw
    have hwEq : w = residualMate G h y := by
      simp only [residualPair, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.resolve_left (fun he => hne (congrArg label he.symm))
    have hAdj : G.Adj y.val w.val := by rw [hwEq]; exact residualMate_adj G h y
    exact residualNeighbors_edge_disjoint_labels G h hNot y.property w.property hAdj

theorem residualTriangleView_multiplicity (h : G.IsSRGWith 99 14 1 2) {z x : V}
    (hNot : ¬ G.Adj z x) (a : V) :
    FloodAsymmetrySlotCode.viewMultiplicity (residualTriangleView G h hNot) a =
      ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card := by
  let label := residualLabelEmbedding G h hNot
  let count (y : V) : ℕ := if a ∈ commons G z y then 1 else 0
  let pairs := residualPairs G h z x
  unfold FloodAsymmetrySlotCode.viewMultiplicity residualTriangleView
  change (∑ p ∈ pairs.image (Finset.map label), ∑ b ∈ p, (if a ∈ b then 1 else 0)) = _
  rw [Finset.sum_image (fun p _ q _ he => Finset.map_injective label he)]
  simp only [Finset.sum_map]
  change (∑ p ∈ residualPairs G h z x, ∑ y ∈ id p, count y.val) = _
  rw [← Finset.sum_biUnion (t := id) (residualPairs_disjoint G h z x), residualPairs_union]
  change (∑ y ∈ (residualNeighbors G z x).attach, count y.val) = _
  rw [Finset.sum_attach]
  simp only [count, Finset.sum_boole, Nat.cast_id]

/-- For a family of rooted graphs with one residual label profile, the
actual triangle views satisfy the separated-slot bound. -/
theorem card_residualTriangleViews_le {I : Type*} [Fintype I]
    (graphs : I → SimpleGraph V) [∀ i, DecidableRel (graphs i).Adj]
    (hGraphs : ∀ i, (graphs i).IsSRGWith 99 14 1 2) {z x : V}
    (hzx : z ≠ x) (hOutside : ∀ i, ¬ (graphs i).Adj z x) (d : V → ℕ)
    (hDegree : ∀ i a, ((residualNeighbors (graphs i) z x).filter
      (fun y => a ∈ commons (graphs i) z y)).card = d a) :
    (univ.image (fun i => residualTriangleView (graphs i) (hGraphs i) (hOutside i))).card ≤
      799811085 := by
  let view (i : I) := residualTriangleView (graphs i) (hGraphs i) (hOutside i)
  let views := univ.image view
  change views.card ≤ _
  by_cases hNonempty : views.Nonempty
  · obtain ⟨v, hv⟩ := hNonempty
    obtain ⟨i₀, _, _⟩ := Finset.mem_image.mp hv
    have hShape (i : I) : FloodAsymmetrySlotCode.ViewShape (view i) :=
      residualTriangleView_shape (graphs i) (hGraphs i) hzx (hOutside i)
    have hMult (i : I) (a : V) : FloodAsymmetrySlotCode.viewMultiplicity (view i) a = d a :=
      (residualTriangleView_multiplicity (graphs i) (hGraphs i) (hOutside i) a).trans (hDegree i a)
    have hSum : (∑ a, d a) = 20 := by
      simpa only [hMult i₀] using (hShape i₀).sum_multiplicities
    have hEight : 8 ≤ (univ.filter (fun a => d a = 2)).card := by
      have hInner := eight_le_card_residual_double_labels (graphs i₀) (hGraphs i₀) hzx (hOutside i₀)
      simp only [hDegree i₀] at hInner
      refine hInner.trans (Finset.card_le_card ?_)
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    refine FloodAsymmetrySlotCode.triangle_views_card_le views d hSum hEight ?_ ?_
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hShape i
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hMult i
  · simp [Finset.not_nonempty_iff_eq_empty.mp hNonempty]

end ResidualViews

/-- Constant comparison for the counting argument. The first bound is the
number of distinct root and fan labellings per asymmetric isomorphism
class. The second is obtained by counting local triangle data. -/
theorem asymmetry_count_lt (classes labelled : ℕ)
    (hLabelling : classes * 63866880 ≤ labelled)
    (hLocalCount : labelled ≤ 10395 ^ 14 * 2416870999 ^ 28) :
    classes < 15 * 10 ^ 310 := by
  have hPower : (10 : ℕ) ^ 310 = 10 ^ 155 * 10 ^ 155 := by rw [← pow_add]
  have hNumerical : (10395 : ℕ) ^ 14 * 2416870999 ^ 28 <
      (15 * 10 ^ 310) * 63866880 := by norm_num [hPower]
  exact Nat.lt_of_mul_lt_mul_right (hLabelling.trans hLocalCount |>.trans_lt hNumerical)

/-- Count rooted descriptions from uniform bounds on the local triangle views.
Each section of descriptions with the same fan matchings is counted by its
distinct exterior triangle systems. The assumptions allow the family to be empty. -/
theorem labelled_count_le_of_local_triangle_counts
    {U D Γ : Type*} [Fintype U] [DecidableEq U] [DecidableEq D] [DecidableEq Γ]
    (descriptions : Finset Γ) (fanMatchings : Γ → D)
    (exteriorTriangles : Γ → Finset (Finset U)) (localCap : ℕ)
    (hExterior : Fintype.card U = 84)
    (hMatchings : (descriptions.image fanMatchings).card ≤ 10395 ^ 14)
    (hInjective : Set.InjOn (fun g => (fanMatchings g, exteriorTriangles g)) descriptions)
    (hTriples : ∀ g ∈ descriptions, ∀ t ∈ exteriorTriangles g, t.card = 3)
    (hLocal : ∀ d ∈ descriptions.image fanMatchings, ∀ u : U,
      ((descriptions.filter (fun g => fanMatchings g = d)).image
        (fun g => (exteriorTriangles g).filter (fun t => u ∈ t))).card ≤ localCap) :
    descriptions.card ≤ 10395 ^ 14 * localCap ^ 28 := by
  have hSection (d : D) (hd : d ∈ descriptions.image fanMatchings) :
      (descriptions.filter (fun g => fanMatchings g = d)).card ≤ localCap ^ 28 := by
    let sectionGraphs := descriptions.filter (fun g => fanMatchings g = d)
    let systems := sectionGraphs.image exteriorTriangles
    have hSameCard : systems.card = sectionGraphs.card := by
      apply Finset.card_image_of_injOn
      intro g hg f hf hEq
      obtain ⟨hgD, hgMatch⟩ := Finset.mem_filter.mp hg
      obtain ⟨hfD, hfMatch⟩ := Finset.mem_filter.mp hf
      exact hInjective hgD hfD (Prod.ext (hgMatch.trans hfMatch.symm) hEq)
    have hSystemTriples : ∀ S ∈ systems, ∀ t ∈ S, t.card = 3 := by
      intro S hS
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hS
      exact hTriples g (Finset.mem_filter.mp hg).1
    have hSystemLocal (u : U) :
        (systems.image (fun S => S.filter (fun t => u ∈ t))).card ≤ localCap := by
      simpa only [systems, sectionGraphs, Finset.image_image, Function.comp_def] using hLocal d hd u
    have hSize := FloodAsymmetryCover.triangle_families_card_le systems 28 localCap
      (by simpa using hExterior) hSystemTriples hSystemLocal
    rwa [hSameCard] at hSize
  calc
    descriptions.card = ∑ d ∈ descriptions.image fanMatchings,
        (descriptions.filter (fun g => fanMatchings g = d)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ d ∈ descriptions.image fanMatchings, (localCap : ℕ) ^ 28 :=
      Finset.sum_le_sum hSection
    _ = (descriptions.image fanMatchings).card * localCap ^ 28 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hMatchings

/-- From local triangle capacities to the bound on asymmetric classes.
Each section of descriptions with the same fan matchings is counted by its
distinct exterior triangle systems. The assumptions allow the family to be empty. -/
theorem asymmetry_count_lt_of_local_triangle_counts
    {U D Γ : Type*} [Fintype U] [DecidableEq U] [DecidableEq D] [DecidableEq Γ]
    (descriptions : Finset Γ) (fanMatchings : Γ → D)
    (exteriorTriangles : Γ → Finset (Finset U)) (classes : ℕ)
    (hExterior : Fintype.card U = 84)
    (hLabelling : classes * 63866880 ≤ descriptions.card)
    (hMatchings : (descriptions.image fanMatchings).card ≤ 10395 ^ 14)
    (hInjective : Set.InjOn (fun g => (fanMatchings g, exteriorTriangles g)) descriptions)
    (hTriples : ∀ g ∈ descriptions, ∀ t ∈ exteriorTriangles g, t.card = 3)
    (hLocal : ∀ d ∈ descriptions.image fanMatchings, ∀ u : U,
      ((descriptions.filter (fun g => fanMatchings g = d)).image
        (fun g => (exteriorTriangles g).filter (fun t => u ∈ t))).card ≤ 2416870999) :
    classes < 15 * 10 ^ 310 := by
  exact asymmetry_count_lt classes descriptions.card hLabelling
    (labelled_count_le_of_local_triangle_counts descriptions fanMatchings exteriorTriangles
      2416870999 hExterior hMatchings hInjective hTriples hLocal)

/-- Numerical consequence of the separated-slot bound on each local view. -/
theorem asymmetry_count_lt_of_slot_capacity (classes labelled : ℕ)
    (hLabelling : classes * 63866880 ≤ labelled)
    (hLocalCount : labelled ≤ 10395 ^ 14 * 799811085 ^ 28) :
    classes < 52 * 10 ^ 296 := by
  have hPower : (10 : ℕ) ^ 296 = 10 ^ 148 * 10 ^ 148 := by rw [← pow_add]
  have hCompar : (10395 : ℕ) ^ 14 * 799811085 ^ 28 <
      (52 * 10 ^ 296) * 63866880 := by norm_num [hPower]
  exact Nat.lt_of_mul_lt_mul_right (hLabelling.trans hLocalCount |>.trans_lt hCompar)

end FloodAsymmetryCount
end

section

/-!
# Counting perfect pairings

Fix one point and split by its partner. Restricting to the complement of
the selected pair gives a bijection in each fibre.
-/

namespace FloodAsymmetryPairings

open Finset
open scoped BigOperators

noncomputable section

universe u

/-- A perfect pairing as its fixed-point-free partner map. -/
@[ext] structure Pairing (A : Type u) where
  partner : A → A
  involutive : Function.Involutive partner
  ne_self : ∀ x, partner x ≠ x

namespace Pairing

variable {A : Type u}

instance [Fintype A] : Fintype (Pairing A) := by
  classical
  exact Fintype.ofInjective partner (fun _ _ he => Pairing.ext he)

private abbrev Remaining (x y : A) := {a : A // a ≠ x ∧ a ≠ y}

private def restrict {x y : A} (p : Pairing A) (hxy : p.partner x = y) :
    Pairing (Remaining x y) := by
  have hyx : p.partner y = x := by rw [← hxy]; exact p.involutive x
  let mate (a : Remaining x y) : Remaining x y :=
    ⟨p.partner a.val, fun h => a.property.2 (p.involutive.injective (h.trans hyx.symm)),
      fun h => a.property.1 (p.involutive.injective (h.trans hxy.symm))⟩
  exact ⟨mate, fun a => Subtype.ext (p.involutive a.val),
    fun a he => p.ne_self a.val (congrArg Subtype.val he)⟩

private def extend [DecidableEq A] (x y : A) (hyx : y ≠ x)
    (p : Pairing (Remaining x y)) : Pairing A := by
  let mate (a : A) := if hx : a = x then y else
    if hy : a = y then x else (p.partner ⟨a, hx, hy⟩).val
  have hx : mate x = y := by simp [mate]
  have hy : mate y = x := by simp [mate, hyx]
  have hRest (a : Remaining x y) : mate a.val = (p.partner a).val := by
    simp [mate, a.property.1, a.property.2]
  refine ⟨mate, ?_, ?_⟩
  · intro a
    by_cases ha : a = x
    · subst a
      rw [hx, hy]
    by_cases hb : a = y
    · subst a
      rw [hy, hx]
    let r : Remaining x y := ⟨a, ha, hb⟩
    change mate (mate r.val) = r.val
    rw [hRest r, hRest (p.partner r)]
    exact congrArg Subtype.val (p.involutive r)
  · intro a
    by_cases ha : a = x
    · subst a
      rw [hx]
      exact hyx
    by_cases hb : a = y
    · subst a
      rw [hy]
      exact hyx.symm
    let r : Remaining x y := ⟨a, ha, hb⟩
    change mate r.val ≠ r.val
    rw [hRest r]
    exact fun he => p.ne_self r (Subtype.ext he)

private def fixedPartnerEquiv [DecidableEq A] (x y : A) (hyx : y ≠ x) :
    {p : Pairing A // p.partner x = y} ≃ Pairing (Remaining x y) where
  toFun p := restrict p.val p.property
  invFun p := ⟨extend x y hyx p, by simp [extend]⟩
  left_inv := by
    rintro ⟨p, hp⟩
    apply Subtype.ext
    ext a
    by_cases ha : a = x
    · subst a
      simp [extend, hp]
    by_cases hb : a = y
    · subst a
      have hpy : p.partner y = x := by rw [← hp]; exact p.involutive x
      simp [extend, hyx, hpy]
    · simp [extend, restrict, ha, hb]
  right_inv := by
    intro p
    ext a
    simp [extend, restrict, a.property.1, a.property.2]

private theorem card_remaining [Fintype A] [DecidableEq A] (x y : A) (h : y ≠ x) :
    Fintype.card (Remaining x y) = Fintype.card A - 2 := by
  have hFilter : (univ.filter (fun a : A => a ≠ x ∧ a ≠ y)) =
      (univ : Finset A) \ {x, y} := by
    ext a
    simp
  rw [Fintype.card_subtype, hFilter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_pair h.symm]

private theorem card_other [Fintype A] [DecidableEq A] (x : A) :
    Fintype.card {y : A // y ≠ x} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- A set of 2n points has exactly the odd double factorial of 2n-1
perfect pairings. The empty set has one pairing. -/
theorem card_even (n : ℕ) {A : Type u} [Fintype A] (hCard : Fintype.card A = 2 * n) :
    Fintype.card (Pairing A) = ∏ i ∈ range n, (2 * i + 1) := by
  classical
  induction n generalizing A with
  | zero =>
      have hZero : Fintype.card A = 0 := by simpa using hCard
      letI : IsEmpty A := Fintype.card_eq_zero_iff.mp hZero
      let p : Pairing A := ⟨id, fun _ => rfl, fun x => isEmptyElim x⟩
      letI : Unique (Pairing A) := ⟨⟨p⟩, fun q => by ext x; exact isEmptyElim x⟩
      simp
  | succ n ih =>
      obtain ⟨x⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
      let pick (p : Pairing A) : {y : A // y ≠ x} := ⟨p.partner x, p.ne_self x⟩
      have hFibre (y : {y : A // y ≠ x}) :
          Fintype.card {p // pick p = y} = ∏ i ∈ range n, (2 * i + 1) := by
        let e : {p // pick p = y} ≃ {p : Pairing A // p.partner x = y.val} :=
          Equiv.subtypeEquiv (Equiv.refl _) (fun p => Subtype.ext_iff)
        rw [Fintype.card_congr (e.trans (fixedPartnerEquiv x y.val y.property))]
        apply ih
        rw [card_remaining x y.val y.property, hCard]
        omega
      calc
        _ = Fintype.card (Σ y, {p // pick p = y}) :=
          (Fintype.card_congr (Equiv.sigmaFiberEquiv pick)).symm
        _ = (Fintype.card A - 1) * ∏ i ∈ range n, (2 * i + 1) := by
          rw [Fintype.card_sigma]
          simp only [hFibre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_other, Nat.cast_id]
        _ = (∏ i ∈ range n, (2 * i + 1)) * (2 * n + 1) := by
          rw [hCard, mul_comm]
          congr 1
        _ = _ := (Finset.prod_range_succ _ _).symm

theorem card_twelve [Fintype A] (h : Fintype.card A = 12) :
    Fintype.card (Pairing A) = 10395 := by
  rw [card_even 6 (by simpa using h)]
  norm_num [Finset.prod_range_succ]

/-- Coordinates for a perfect pairing. The first coordinate specifies a
pair and changing the Boolean specifies its other endpoint. -/
theorem exists_pair_coordinates [Fintype A] (p : Pairing A) (n : ℕ)
    (hCard : Fintype.card A = 2 * n) :
    ∃ e : Fin n × Bool ≃ A, ∀ i b, p.partner (e (i, b)) = e (i, !b) := by
  classical
  let rank := Fintype.equivFin A
  let Lead := {a : A // rank a < rank (p.partner a)}
  let pick (a : Lead × Bool) := if a.2 then p.partner a.1.val else a.1.val
  have hCross (a b : Lead) : a.val ≠ p.partner b.val := by
    intro h
    have hp : p.partner a.val = b.val := by
      rw [h]
      exact p.involutive b.val
    have ha := a.property
    have hb := b.property
    rw [hp] at ha
    rw [← h] at hb
    exact (lt_asymm ha) hb
  have hInj : Function.Injective pick := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    cases x <;> cases y
    · exact Prod.ext (Subtype.ext (by simpa [pick] using he)) rfl
    · exact (hCross a b (by simpa [pick] using he)).elim
    · exact (hCross b a (by simpa [pick] using he.symm)).elim
    · exact Prod.ext
        (Subtype.ext (p.involutive.injective (by simpa [pick] using he))) rfl
  have hSurj : Function.Surjective pick := by
    intro a
    by_cases h : rank a < rank (p.partner a)
    · exact ⟨(⟨a, h⟩, false), by simp [pick]⟩
    · have hOther : rank (p.partner a) < rank a :=
        lt_of_le_of_ne (le_of_not_gt h) (fun he => p.ne_self a (rank.injective he))
      have hLead : rank (p.partner a) < rank (p.partner (p.partner a)) := by
        rwa [p.involutive a]
      exact ⟨(⟨p.partner a, hLead⟩, true), by simpa [pick] using p.involutive a⟩
  let eq : Lead × Bool ≃ A := Equiv.ofBijective pick ⟨hInj, hSurj⟩
  have hLead : Fintype.card Lead = n := by
    have h := Fintype.card_congr eq
    simp only [Fintype.card_prod, Fintype.card_bool, hCard] at h
    omega
  let choose : Fin n ≃ Lead := (Fintype.equivFinOfCardEq hLead).symm
  let e : Fin n × Bool ≃ A := (Equiv.prodCongr choose (Equiv.refl Bool)).trans eq
  refine ⟨e, fun i b => ?_⟩
  cases b <;> simp [e, eq, pick]
  exact p.involutive _

end Pairing

end

end FloodAsymmetryPairings
end

section

/-!
# Perfect pairings of the disjoint-pair graph on five elements

If a first pairing joins two disjoint pairs, a disjoint second pairing must
send each of them to a pair containing the fifth element. A further forced
partner in the second pairing then forces a collision in the first.
-/

namespace FloodAsymmetryKneserPairings

open Finset
open FloodAsymmetryPairings (Pairing)

noncomputable section

variable {A : Type*} [DecidableEq A]

/-- The two-element subsets of a fixed ground set. -/
abbrev PairsIn (S : Finset A) := ↥(S.powersetCard 2)

omit [DecidableEq A] in
private theorem pair_subset {S : Finset A} (I : PairsIn S) : I.val ⊆ S :=
  (Finset.mem_powersetCard.mp I.property).1

omit [DecidableEq A] in
private theorem pair_card {S : Finset A} (I : PairsIn S) : I.val.card = 2 :=
  (Finset.mem_powersetCard.mp I.property).2

private def mkPair (S : Finset A) {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : PairsIn S :=
  ⟨{a, b}, Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩, Finset.card_pair hne⟩⟩

private theorem other_element_of_card_two {X : Finset A} (hX : X.card = 2) {a : A} (ha : a ∈ X) :
    ∃ b, a ≠ b ∧ X = {a, b} := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hX
  rw [he, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy, he⟩
  · exact ⟨x, hxy.symm, he.trans (Finset.pair_comm _ _)⟩

private theorem card_two_subset_three {X : Finset A} (hX : X.card = 2) {a b c : A}
    (hSub : X ⊆ {a, b, c}) (hbc : b ≠ c) :
    X = {a, b} ∨ X = {a, c} ∨ X = {b, c} := by
  by_cases ha : a ∈ X
  · obtain ⟨d, hne, he⟩ := other_element_of_card_two hX ha
    have hd : d ∈ ({a, b, c} : Finset A) := hSub (by rw [he]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h
    · exact (hne h.symm).elim
    · exact Or.inl (he.trans (by rw [h]))
    · exact Or.inr (Or.inl (he.trans (by rw [h])))
  · right
    right
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact (Finset.mem_insert.mp (hSub hd)).resolve_left (fun h => ha (h ▸ hd))
    · rw [hX, Finset.card_pair hbc]

private theorem partner_choices {S : Finset A} (hS : S.card = 5) (p : Pairing (PairsIn S))
    (hd : ∀ X, Disjoint X.val (p.partner X).val) (X : PairsIn S)
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S \ X.val) (hb : b ∈ S \ X.val) (hc : c ∈ S \ X.val) :
    (p.partner X).val = {a, b} ∨ (p.partner X).val = {a, c} ∨ (p.partner X).val = {b, c} := by
  have hSize : ({a, b, c} : Finset A).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have he : ({a, b, c} : Finset A) = S \ X.val := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · rw [hSize, Finset.card_sdiff_of_subset (pair_subset X), hS, pair_card X]
  apply card_two_subset_three (pair_card (p.partner X)) _ hbc
  rw [he]
  exact Finset.subset_sdiff.mpr ⟨pair_subset (p.partner X), (hd X).symm⟩

/-- When the ground set is a disjoint pair of pairs and one more element,
the other possibilities for a neighbor of the first pair use the fifth
element and one member of the second pair. -/
private theorem alternative_partner {S I J : Finset A} {c : A} (hS : S = insert c (I ∪ J))
    (hJ : J.card = 2) (X : PairsIn S) (hd : Disjoint I X.val) (hNe : X.val ≠ J) :
    ∃ b ∈ J, X.val = {c, b} := by
  have hSub : X.val ⊆ insert c J := by
    intro u hu
    have h := pair_subset X hu
    rw [hS, Finset.mem_insert, Finset.mem_union] at h
    exact Finset.mem_insert.mpr (h.imp_right fun hm =>
      hm.resolve_left (fun hi => Finset.disjoint_left.mp hd hi hu))
  by_cases hc : c ∈ X.val
  · obtain ⟨b, hcb, he⟩ := other_element_of_card_two (pair_card X) hc
    have hb := hSub (show b ∈ X.val by rw [he]; simp)
    exact ⟨b, (Finset.mem_insert.mp hb).resolve_left hcb.symm, he⟩
  · exfalso
    apply hNe
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      exact (Finset.mem_insert.mp (hSub hu)).resolve_left (fun h => hc (h ▸ hu))
    · rw [hJ, pair_card X]

/-- Two perfect pairings on the disjoint-pair graph of a five-element set
cannot be disjoint. The proof forces partners locally from one edge. -/
theorem no_disjoint_pairings {S : Finset A} (hS : S.card = 5)
    (p q : Pairing (PairsIn S))
    (hp : ∀ I, Disjoint I.val (p.partner I).val)
    (hq : ∀ I, Disjoint I.val (q.partner I).val)
    (hSep : ∀ I, p.partner I ≠ q.partner I) : False := by
  have hPos : 0 < (S.powersetCard 2).card := by
    rw [Finset.card_powersetCard, hS]
    norm_num [Nat.choose_two_right]
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hPos
  let I : PairsIn S := ⟨i, hi⟩
  let J := p.partner I
  have hIJ : Disjoint I.val J.val := hp I
  have hpJ : p.partner J = I := p.involutive I
  have hSub : I.val ∪ J.val ⊆ S := Finset.union_subset (pair_subset I) (pair_subset J)
  have hOne : (S \ (I.val ∪ J.val)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSub, hS, Finset.card_union_of_disjoint hIJ, pair_card I, pair_card J]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hOne
  have hcIn : c ∈ S \ (I.val ∪ J.val) := by rw [hc]; simp
  obtain ⟨hcS, hcDis⟩ := Finset.mem_sdiff.mp hcIn
  have hcI : c ∉ I.val := fun hc => hcDis (Finset.mem_union_left _ hc)
  have hcJ : c ∉ J.val := fun hc => hcDis (Finset.mem_union_right _ hc)
  have hGround : S = insert c (I.val ∪ J.val) := by
    ext u
    constructor
    · intro hu
      by_cases he : u ∈ I.val ∪ J.val
      · exact Finset.mem_insert.mpr (Or.inr he)
      · have hz := Finset.mem_sdiff.mpr ⟨hu, he⟩
        rw [hc, Finset.mem_singleton] at hz
        exact Finset.mem_insert.mpr (Or.inl hz)
    · intro hu
      exact (Finset.mem_insert.mp hu).elim (fun h => h.symm ▸ hcS) (fun h => hSub h)
  obtain ⟨b₀, hb₀, hqI⟩ := alternative_partner hGround (pair_card J) (q.partner I) (hq I)
    (fun he => hSep I (Subtype.ext he.symm))
  obtain ⟨a₀, ha₀, hqJ⟩ := alternative_partner (by rw [Finset.union_comm]; exact hGround)
    (pair_card I) (q.partner J) (hq J)
    (fun he => hSep J (hpJ.trans (Subtype.ext he.symm)))
  obtain ⟨a₁, haa, hI⟩ := other_element_of_card_two (pair_card I) ha₀
  obtain ⟨b₁, hbb, hJ⟩ := other_element_of_card_two (pair_card J) hb₀
  have ha₁ : a₁ ∈ I.val := by rw [hI]; simp
  have hb₁ : b₁ ∈ J.val := by rw [hJ]; simp
  have ha₀S := pair_subset I ha₀
  have ha₁S := pair_subset I ha₁
  have hb₀S := pair_subset J hb₀
  have hb₁S := pair_subset J hb₁
  have hca₀ : c ≠ a₀ := fun he => hcI (he.symm ▸ ha₀)
  have hca₁ : c ≠ a₁ := fun he => hcI (he.symm ▸ ha₁)
  have hcb₀ : c ≠ b₀ := fun he => hcJ (he.symm ▸ hb₀)
  have hcb₁ : c ≠ b₁ := fun he => hcJ (he.symm ▸ hb₁)
  have hCross {a b : A} (ha : a ∈ I.val) (hb : b ∈ J.val) : a ≠ b := fun he =>
    Finset.disjoint_left.mp hIJ ha (he.symm ▸ hb)
  have hab₀₀ := hCross ha₀ hb₀
  have hab₀₁ := hCross ha₀ hb₁
  have hab₁₀ := hCross ha₁ hb₀
  have hab₁₁ := hCross ha₁ hb₁
  let F := mkPair S ha₁S hb₁S hab₁₁
  let X := mkPair S hcS ha₁S hca₁
  let Y := mkPair S hcS hb₁S hcb₁
  have hFI : F ≠ I := fun he =>
    Finset.disjoint_left.mp hIJ (show b₁ ∈ I.val by rw [← he]; simp [F, mkPair]) hb₁
  have hFJ : F ≠ J := fun he =>
    Finset.disjoint_left.mp hIJ ha₁ (show a₁ ∈ J.val by rw [← he]; simp [F, mkPair])
  have hXF : X ≠ F := by
    intro he
    have hm : c ∈ F.val := by rw [← he]; simp [X, mkPair]
    simp [F, mkPair, hca₁, hcb₁] at hm
  have hYF : Y ≠ F := by
    intro he
    have hm : c ∈ F.val := by rw [← he]; simp [Y, mkPair]
    simp [F, mkPair, hca₁, hcb₁] at hm
  have hXqJ : X ≠ q.partner J := by
    intro he
    have hm : a₁ ∈ (q.partner J).val := by rw [← he]; simp [X, mkPair]
    simp [hqJ, hca₁.symm, haa.symm] at hm
  have hYqI : Y ≠ q.partner I := by
    intro he
    have hm : b₁ ∈ (q.partner I).val := by rw [← he]; simp [Y, mkPair]
    simp [hqI, hcb₁.symm, hbb.symm] at hm
  have hXI : X ≠ I := fun he => hcI (by rw [← he]; simp [X, mkPair])
  have hYJ : Y ≠ J := fun he => hcJ (by rw [← he]; simp [Y, mkPair])
  have hXY : X ≠ Y := by
    intro he
    have hm : a₁ ∈ Y.val := by rw [← he]; simp [X, mkPair]
    simp [Y, mkPair, hca₁.symm, hab₁₁] at hm
  have choiceF : (q.partner F).val = {c, a₀} ∨ (q.partner F).val = {c, b₀} ∨
      (q.partner F).val = {a₀, b₀} :=
    partner_choices hS q hq F hca₀ hcb₀ hab₀₀
      (by simp [F, mkPair, hcS, hca₁, hcb₁])
      (by simp [F, mkPair, ha₀S, haa, hab₀₁])
      (by simp [F, mkPair, hb₀S, hab₁₀.symm, hbb])
  have hqF : (q.partner F).val = {a₀, b₀} := by
    rcases choiceF with he | he | he
    · exact (hFJ (q.involutive.injective (Subtype.ext (he.trans hqJ.symm)))).elim
    · exact (hFI (q.involutive.injective (Subtype.ext (he.trans hqI.symm)))).elim
    · exact he
  have choiceX (r : Pairing (PairsIn S)) (hr : ∀ U, Disjoint U.val (r.partner U).val) :
      (r.partner X).val = {a₀, b₀} ∨ (r.partner X).val = {a₀, b₁} ∨
        (r.partner X).val = J.val := by
    rw [hJ]
    exact partner_choices hS r hr X hab₀₀ hab₀₁ hbb
      (by simp [X, mkPair, ha₀S, hca₀.symm, haa])
      (by simp [X, mkPair, hb₀S, hcb₀.symm, hab₁₀.symm])
      (by simp [X, mkPair, hb₁S, hcb₁.symm, hab₁₁.symm])
  have choiceY (r : Pairing (PairsIn S)) (hr : ∀ U, Disjoint U.val (r.partner U).val) :
      (r.partner Y).val = {a₀, b₀} ∨ (r.partner Y).val = {a₁, b₀} ∨
        (r.partner Y).val = I.val := by
    rw [hI]
    have h := partner_choices hS r hr Y hab₀₀ haa hab₁₀.symm
      (by simp [Y, mkPair, ha₀S, hca₀.symm, hab₀₁])
      (by simp [Y, mkPair, hb₀S, hcb₀.symm, hbb])
      (by simp [Y, mkPair, ha₁S, hca₁.symm, hab₁₁])
    rcases h with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl (he.trans (Finset.pair_comm _ _)))
  have hqX : (q.partner X).val = {a₀, b₁} := by
    rcases choiceX q hq with he | he | he
    · exact (hXF (q.involutive.injective (Subtype.ext (he.trans hqF.symm)))).elim
    · exact he
    · exact (hXqJ (q.involutive.injective ((Subtype.ext he).trans (q.involutive J).symm))).elim
  have hqY : (q.partner Y).val = {a₁, b₀} := by
    rcases choiceY q hq with he | he | he
    · exact (hYF (q.involutive.injective (Subtype.ext (he.trans hqF.symm)))).elim
    · exact he
    · exact (hYqI (q.involutive.injective ((Subtype.ext he).trans (q.involutive I).symm))).elim
  have hpX : (p.partner X).val = {a₀, b₀} := by
    rcases choiceX p hp with he | he | he
    · exact he
    · exact (hSep X (Subtype.ext (he.trans hqX.symm))).elim
    · exact (hXI (p.involutive.injective (Subtype.ext he))).elim
  have hpY : (p.partner Y).val = {a₀, b₀} := by
    rcases choiceY p hp with he | he | he
    · exact he
    · exact (hSep Y (Subtype.ext (he.trans hqY.symm))).elim
    · exact (hYJ (p.involutive.injective ((Subtype.ext he).trans hpJ.symm))).elim
  exact hXY (p.involutive.injective (Subtype.ext (hpX.trans hpY.symm)))

end

end FloodAsymmetryKneserPairings
end

section

/-!
# Counting completions of a fixed rooted neighbourhood

The rows incident with the root or its neighbours fix the exterior
vertices and their labels. The edges between vertices with intersecting
labels are then recorded by one perfect pairing for every root neighbour.
-/

namespace FloodAsymmetryRootCount

open Finset FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryPairings
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

local instance pairingDecidable (A : Type*) : DecidableEq (Pairing A) :=
  Classical.decEq _

/-- Agreement on all adjacency entries incident with a root or a neighbour. -/
abbrev AgreeNear (K H : SimpleGraph V) (z : V) : Prop :=
  ∀ x y, z = x ∨ z = y ∨ K.Adj z x ∨ K.Adj z y → (K.Adj x y ↔ H.Adj x y)

/-- Strongly regular completions of the fixed adjacency entries. -/
abbrev Completion (K : SimpleGraph V) (z : V) :=
  {G : SimpleGraph V // G.IsSRGWith 99 14 1 2 ∧ AgreeNear K G z}

instance (K : SimpleGraph V) (z : V) : Fintype (Completion K z) :=
  Fintype.ofFinite _

/-- Vertices outside the root and its immediate neighbourhood. -/
def exterior (K : SimpleGraph V) (z : V) : Finset V :=
  univ \ insert z (K.neighborFinset z)

theorem mem_exterior (K : SimpleGraph V) {z x : V} :
    x ∈ exterior K z ↔ z ≠ x ∧ ¬ K.Adj z x := by
  simp [exterior, ne_comm]

/-- All exterior vertices carrying a given neighbour label. -/
def fanFiber (K : SimpleGraph V) (z a : V) : Finset V :=
  (exterior K z).filter (K.Adj a)

theorem mem_fanFiber (K : SimpleGraph V) {z a x : V} :
    x ∈ fanFiber K z a ↔ (z ≠ x ∧ ¬ K.Adj z x) ∧ K.Adj a x := by
  simp only [fanFiber, Finset.mem_filter, mem_exterior]

omit [DecidableEq V] in
private theorem fan_card (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2) :
    (K.neighborFinset z).card = 14 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, hK.regular z]

theorem exterior_card (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2) :
    (exterior K z).card = 84 := by
  unfold exterior
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hK.card,
    Finset.card_insert_of_notMem (by simp), fan_card K z hK]

theorem fanFiber_card (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (a : ↥(K.neighborFinset z)) : (fanFiber K z a.val).card = 12 := by
  have ha : K.Adj z a.val := by simpa only [SimpleGraph.mem_neighborFinset] using a.property
  obtain ⟨b, hb, hbUnique⟩ := local_matching K hK ha
  have hRows : K.neighborFinset a.val = insert z (insert b (fanFiber K z a.val)) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, mem_fanFiber]
    constructor
    · intro hax
      by_cases hzx : z = x
      · exact Or.inl hzx.symm
      by_cases hzx' : K.Adj z x
      · exact Or.inr (Or.inl (hbUnique x ⟨hzx', hax⟩))
      · exact Or.inr (Or.inr ⟨⟨hzx, hzx'⟩, hax⟩)
    · rintro (rfl | rfl | ⟨_, hax⟩)
      · exact ha.symm
      · exact hb.2
      · exact hax
  have hB : b ∉ fanFiber K z a.val := fun hm => (mem_fanFiber K |>.mp hm).1.2 hb.1
  have hZ : z ∉ insert b (fanFiber K z a.val) := by
    simp [mem_fanFiber, hb.1.ne]
  have hDegree := fan_card K a.val hK
  rw [hRows, Finset.card_insert_of_notMem hZ, Finset.card_insert_of_notMem hB] at hDegree
  omega

omit [Fintype V] [DecidableEq V] in
private theorem agree_fan {K G : SimpleGraph V} {z : V}
    (agree : AgreeNear K G z) (x : V) : K.Adj z x ↔ G.Adj z x :=
  agree z x (Or.inl rfl)

omit [Fintype V] [DecidableEq V] in
theorem agree_of_reference {K G H : SimpleGraph V} {z : V}
    (left : AgreeNear K G z) (right : AgreeNear K H z) : AgreeNear G H z := by
  intro x y hNear
  have hK : z = x ∨ z = y ∨ K.Adj z x ∨ K.Adj z y := by
    rwa [agree_fan left x, agree_fan left y]
  exact (left x y hK).symm.trans (right x y hK)

private theorem fiber_partner_existsUnique (K : SimpleGraph V) (z : V)
    (G : Completion K z) (a : ↥(K.neighborFinset z)) (y : ↥(fanFiber K z a.val)) :
    ∃! w : ↥(fanFiber K z a.val), G.val.Adj y.val w.val := by
  have ha : K.Adj z a.val := by simpa only [SimpleGraph.mem_neighborFinset] using a.property
  have hNear (u : V) : K.Adj a.val u ↔ G.val.Adj a.val u :=
    G.property.2 a.val u (Or.inr (Or.inr (Or.inl ha)))
  obtain ⟨⟨hzy, hyK⟩, hay⟩ := (mem_fanFiber K).mp y.property
  have hyG : ¬ G.val.Adj z y.val := fun h => hyK ((agree_fan G.property.2 y.val).mpr h)
  obtain ⟨w, hw, hwUnique⟩ := existsUnique_shared_label_neighbor G.val G.property.1 hzy
    ((agree_fan G.property.2 a.val).mp ha) ((hNear y.val).mp hay).symm
  have hzw : z ≠ w := fun he => hyG (he ▸ hw.1.symm)
  have hm : w ∈ fanFiber K z a.val := (mem_fanFiber K).mpr
    ⟨⟨hzw, fun h => hw.2.1 ((agree_fan G.property.2 w).mp h)⟩, (hNear w).mpr hw.2.2⟩
  refine ⟨⟨w, hm⟩, hw.1, ?_⟩
  intro w' hw'
  obtain ⟨⟨_, hw'K⟩, haw'⟩ := (mem_fanFiber K).mp w'.property
  exact Subtype.ext (hwUnique w'.val
    ⟨hw', fun h => hw'K ((agree_fan G.property.2 w'.val).mpr h), (hNear w'.val).mp haw'⟩)

/-- The fourteen pairings induced by a completion in its fan fibres. -/
def pairingCode (K : SimpleGraph V) (z : V) (G : Completion K z)
    (a : ↥(K.neighborFinset z)) : Pairing ↥(fanFiber K z a.val) := by
  let mate (y) := Classical.choose (fiber_partner_existsUnique K z G a y)
  have hadj (y) : G.val.Adj y.val (mate y).val :=
    (Classical.choose_spec (fiber_partner_existsUnique K z G a y)).1
  refine ⟨mate, ?_, ?_⟩
  · intro y
    exact ((Classical.choose_spec (fiber_partner_existsUnique K z G a (mate y))).2
      y (hadj y).symm).symm
  · intro y h
    exact (hadj y).ne' (congrArg Subtype.val h)

private theorem pairingCode_adj (K : SimpleGraph V) (z : V) (G : Completion K z)
    (a : ↥(K.neighborFinset z)) (x y : ↥(fanFiber K z a.val)) :
    G.val.Adj x.val y.val ↔ (pairingCode K z G a).partner x = y := by
  let h := Classical.choose_spec (fiber_partner_existsUnique K z G a x)
  exact ⟨fun hxy => (h.2 y hxy).symm, fun he => he ▸ h.1⟩

/-- The product of the fourteen pairing spaces has exactly the expected
size. Some of its elements may have no completion. -/
theorem card_pairing_codes (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2) :
    Fintype.card (∀ a : ↥(K.neighborFinset z), Pairing ↥(fanFiber K z a.val)) = 10395 ^ 14 := by
  rw [Fintype.card_pi]
  calc
    _ = ∏ _a : ↥(K.neighborFinset z), (10395 : ℕ) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      apply Pairing.card_twelve
      rw [Fintype.card_coe, fanFiber_card K z hK]
    _ = _ := by simp [fan_card K z hK]

theorem shared_edges_agree (K : SimpleGraph V) (z : V) (G H : Completion K z)
    (hCode : pairingCode K z G = pairingCode K z H)
    (x y : V) (hzx : z ≠ x) (hx : ¬ G.val.Adj z x)
    (hzy : z ≠ y) (hy : ¬ G.val.Adj z y)
    (hShare : ¬ Disjoint (commons G.val z x) (commons G.val z y)) :
    G.val.Adj x y ↔ H.val.Adj x y := by
  have hX := commons_eq_of_agreeNearRoot K G.val z G.property.2 x
  have hY := commons_eq_of_agreeNearRoot K G.val z G.property.2 y
  rw [← hX, ← hY, Finset.disjoint_left] at hShare
  push Not at hShare
  obtain ⟨a, hax, hay⟩ := hShare
  obtain ⟨hza, hxa⟩ := (mem_commons K).mp hax
  have hya := ((mem_commons K).mp hay).2
  let b : ↥(K.neighborFinset z) := ⟨a, by simpa only [SimpleGraph.mem_neighborFinset] using hza⟩
  let u : ↥(fanFiber K z b.val) := ⟨x, (mem_fanFiber K).mpr
    ⟨⟨hzx, fun he => hx ((agree_fan G.property.2 x).mp he)⟩, hxa.symm⟩⟩
  let v : ↥(fanFiber K z b.val) := ⟨y, (mem_fanFiber K).mpr
    ⟨⟨hzy, fun he => hy ((agree_fan G.property.2 y).mp he)⟩, hya.symm⟩⟩
  calc
    G.val.Adj x y ↔ (pairingCode K z G b).partner u = v := pairingCode_adj K z G b u v
    _ ↔ (pairingCode K z H b).partner u = v := by rw [hCode]
    _ ↔ H.val.Adj x y := (pairingCode_adj K z H b u v).symm

/-- All triangles in the common exterior vertex set. -/
def triangleCode (K : SimpleGraph V) (z : V) (G : Completion K z) :
    Finset (Finset ↥(exterior K z)) :=
  (G.val.induce (↑(exterior K z) : Set V)).cliqueFinset 3

private theorem triangle_card (K : SimpleGraph V) (z : V) (G : Completion K z)
    {t : Finset ↥(exterior K z)} (ht : t ∈ triangleCode K z G) : t.card = 3 :=
  (SimpleGraph.mem_cliqueFinset_iff.mp ht).2

private theorem triple_mem_triangleCode (K : SimpleGraph V) (z : V) (G : Completion K z)
    (x y w : ↥(exterior K z)) :
    {x, y, w} ∈ triangleCode K z G ↔
      G.val.Adj x.val y.val ∧ G.val.Adj x.val w.val ∧ G.val.Adj y.val w.val := by
  simp only [triangleCode, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
    Finset.card_triple_eq_three_iff, Finset.coe_insert, Finset.coe_singleton]
  rw [SimpleGraph.isClique_insert, SimpleGraph.isClique_pair]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨⟨hyw, hX⟩, hxy, hxw, hyw'⟩
    exact ⟨hX y (Or.inl rfl) hxy, hX w (Or.inr rfl) hxw, hyw hyw'⟩
  · rintro ⟨hxy, hxw, hyw⟩
    refine ⟨⟨fun _ => hyw, ?_⟩,
      fun h => hxy.ne (congrArg Subtype.val h),
      fun h => hxw.ne (congrArg Subtype.val h),
      fun h => hyw.ne (congrArg Subtype.val h)⟩
    rintro v (rfl | rfl) _
    · exact hxy
    · exact hxw

private theorem completion_code_injective (K : SimpleGraph V) (z : V) :
    Function.Injective (fun G : Completion K z => (pairingCode K z G, triangleCode K z G)) := by
  intro G H he
  apply Subtype.ext
  refine graph_eq_of_rooted_triangles G.val H.val G.property.1 H.property.1 z
    (agree_of_reference G.property.2 H.property.2)
    (shared_edges_agree K z G H (congrArg Prod.fst he)) ?_
  intro x y w hzx hx hzy hy hzw hw
  let u : ↥(exterior K z) := ⟨x, (mem_exterior K).mpr
    ⟨hzx, fun h => hx ((agree_fan G.property.2 x).mp h)⟩⟩
  let v : ↥(exterior K z) := ⟨y, (mem_exterior K).mpr
    ⟨hzy, fun h => hy ((agree_fan G.property.2 y).mp h)⟩⟩
  let t : ↥(exterior K z) := ⟨w, (mem_exterior K).mpr
    ⟨hzw, fun h => hw ((agree_fan G.property.2 w).mp h)⟩⟩
  change (G.val.Adj u.val v.val ∧ G.val.Adj u.val t.val ∧ G.val.Adj v.val t.val) ↔
    (H.val.Adj u.val v.val ∧ H.val.Adj u.val t.val ∧ H.val.Adj v.val t.val)
  rw [← triple_mem_triangleCode K z G u v t, ← triple_mem_triangleCode K z H u v t,
    show triangleCode K z G = triangleCode K z H from congrArg Prod.snd he]

theorem exterior_of_completion (K : SimpleGraph V) (z : V) (G : Completion K z)
    (x : ↥(exterior K z)) : z ≠ x.val ∧ ¬ G.val.Adj z x.val := by
  obtain ⟨hzx, hx⟩ := (mem_exterior K).mp x.property
  exact ⟨hzx, fun he => hx ((agree_fan G.property.2 x.val).mpr he)⟩

theorem exterior_mem_of_completion (K : SimpleGraph V) (z : V) (G : Completion K z)
    {x : V} (hzx : z ≠ x) (hx : ¬ G.val.Adj z x) : x ∈ exterior K z :=
  (mem_exterior K).mpr ⟨hzx, fun he => hx ((agree_fan G.property.2 x).mp he)⟩

private def exteriorLabels (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2) :
    ↥(exterior K z) ↪ Finset V :=
  ⟨fun x => commons K z x.val, fun x y h =>
    Subtype.ext (exterior_label_injective K hK z
      ((mem_exterior K).mp x.property) ((mem_exterior K).mp y.property) h)⟩

private theorem exteriorLabels_eq (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (G : Completion K z) (x : ↥(exterior K z)) :
    exteriorLabels K z hK x = commons G.val z x.val :=
  commons_eq_of_agreeNearRoot K G.val z G.property.2 x.val

private def triangleStar (K : SimpleGraph V) (z : V) (G : Completion K z)
    (x : ↥(exterior K z)) : Finset (Finset ↥(exterior K z)) :=
  (triangleCode K z G).filter (fun t => x ∈ t)

private def labelStar (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (x : ↥(exterior K z)) (star : Finset (Finset ↥(exterior K z))) :
    Finset (Finset (Finset V)) :=
  star.image (fun t => (t.erase x).map (exteriorLabels K z hK))

private theorem labelStar_eq_view (K : SimpleGraph V) (z : V)
    (hK : K.IsSRGWith 99 14 1 2) (G : Completion K z) (x : ↥(exterior K z)) :
    labelStar K z hK x (triangleStar K z G x) =
      residualTriangleView G.val G.property.1 (exterior_of_completion K z G x).2 := by
  ext p
  rw [mem_residualTriangleView_iff]
  unfold labelStar triangleStar
  constructor
  · intro hp
    obtain ⟨t, ht, htMap⟩ := Finset.mem_image.mp hp
    obtain ⟨htCode, hxt⟩ := Finset.mem_filter.mp ht
    have hPairCard : (t.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hxt, triangle_card K z G htCode]
    obtain ⟨y, w, _, hPair⟩ := Finset.card_eq_two.mp hPairCard
    have htTriple : t = {x, y, w} := by
      rw [← Finset.insert_erase hxt, hPair]
    rw [htTriple] at htCode
    obtain ⟨hxy, hxw, hyw⟩ := (triple_mem_triangleCode K z G x y w).mp htCode
    have hY := exterior_of_completion K z G y
    have hW := exterior_of_completion K z G w
    have hDisY := triangle_edge_labels_disjoint G.val G.property.1 hxy hxw hyw hW.2
    have hDisW := triangle_edge_labels_disjoint G.val G.property.1 hxw hxy hyw.symm hY.2
    refine ⟨y.val, w.val, (mem_residualNeighbors G.val).mpr ⟨hxy, hY.2, hDisY⟩,
      (mem_residualNeighbors G.val).mpr ⟨hxw, hW.2, hDisW⟩, hyw, ?_⟩
    rw [← htMap, hPair, Finset.map_insert, Finset.map_singleton, exteriorLabels_eq K z hK G,
      exteriorLabels_eq K z hK G]
  · rintro ⟨y, w, hy, hw, hyw, rfl⟩
    obtain ⟨hxy, hY, _⟩ := (mem_residualNeighbors G.val).mp hy
    obtain ⟨hxw, hW, _⟩ := (mem_residualNeighbors G.val).mp hw
    have hx := (exterior_of_completion K z G x).2
    let v : ↥(exterior K z) := ⟨y, exterior_mem_of_completion K z G (fun he => hx (he ▸ hxy.symm)) hY⟩
    let u : ↥(exterior K z) := ⟨w, exterior_mem_of_completion K z G (fun he => hx (he ▸ hxw.symm)) hW⟩
    refine Finset.mem_image.mpr ⟨{x, v, u}, Finset.mem_filter.mpr
      ⟨(triple_mem_triangleCode K z G x v u).mpr ⟨hxy, hxw, hyw⟩, by simp⟩, ?_⟩
    have hPair : x ∉ ({v, u} : Finset ↥(exterior K z)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun he => hxy.ne (congrArg Subtype.val he), fun he => hxw.ne (congrArg Subtype.val he)⟩
    rw [Finset.erase_insert hPair, Finset.map_insert, Finset.map_singleton,
      exteriorLabels_eq K z hK G, exteriorLabels_eq K z hK G]

private theorem labelStar_injOn (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (x : ↥(exterior K z)) (stars : Finset (Finset (Finset ↥(exterior K z))))
    (hMember : ∀ s ∈ stars, ∀ t ∈ s, x ∈ t) :
    Set.InjOn (labelStar K z hK x) stars := by
  intro s hs t ht he
  let containing := (univ : Finset (Finset ↥(exterior K z))).filter (fun u => x ∈ u)
  have hInj : Set.InjOn (fun u : Finset ↥(exterior K z) => (u.erase x).map (exteriorLabels K z hK))
      (↑containing : Set (Finset ↥(exterior K z))) := by
    intro a ha b hb h
    have hXa : x ∈ a := (Finset.mem_filter.mp (show a ∈ containing from ha)).2
    have hXb : x ∈ b := (Finset.mem_filter.mp (show b ∈ containing from hb)).2
    have hErase := Finset.map_injective (exteriorLabels K z hK) h
    calc
      a = insert x (a.erase x) := (Finset.insert_erase hXa).symm
      _ = insert x (b.erase x) := congrArg (insert x) hErase
      _ = b := Finset.insert_erase hXb
  have hSub (w : Finset (Finset ↥(exterior K z))) (hw : w ∈ stars) : w ⊆ containing := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMember w hw u hu⟩
  exact (Finset.image_eq_image_iff_of_injOn hInj (hSub s hs) (hSub t ht)).mp he

private theorem card_triangleStars_le (K : SimpleGraph V) (z : V)
    (hK : K.IsSRGWith 99 14 1 2)
    (d : ∀ a : ↥(K.neighborFinset z), Pairing ↥(fanFiber K z a.val))
    (hd : d ∈ (univ : Finset (Completion K z)).image (pairingCode K z))
    (x : ↥(exterior K z)) :
    (((univ : Finset (Completion K z)).filter (fun G => pairingCode K z G = d)).image
      (fun G => triangleStar K z G x)).card ≤ 799811085 := by
  classical
  obtain ⟨base, _, hBase⟩ := Finset.mem_image.mp hd
  let sectionGraphs := (univ : Finset (Completion K z)).filter (fun G => pairingCode K z G = d)
  let stars := sectionGraphs.image (fun G => triangleStar K z G x)
  let graphs (G : ↥sectionGraphs) := G.val.val
  letI : ∀ G : ↥sectionGraphs, DecidableRel (graphs G).Adj := fun G => adjacencyDecidable (graphs G)
  have hGraphs (G : ↥sectionGraphs) : (graphs G).IsSRGWith 99 14 1 2 := G.val.property.1
  have hOutside (G : ↥sectionGraphs) : ¬ (graphs G).Adj z x.val :=
    (exterior_of_completion K z G.val x).2
  let degree (a : V) :=
    ((residualNeighbors base.val z x.val).filter (fun y => a ∈ commons base.val z y)).card
  have hDegree (G : ↥sectionGraphs) (a : V) :
      ((residualNeighbors (graphs G) z x.val).filter (fun y => a ∈ commons (graphs G) z y)).card =
        degree a :=
    residual_label_degree_eq_of_shared_edges (graphs G) base.val (hGraphs G) base.property.1
      ((mem_exterior K).mp x.property).1 (hOutside G)
      (agree_of_reference G.val.property.2 base.property.2)
      (shared_edges_agree K z G.val base ((Finset.mem_filter.mp G.property).2.trans hBase.symm)) a
  have hLocal := card_residualTriangleViews_le graphs hGraphs ((mem_exterior K).mp x.property).1
    hOutside degree hDegree
  have hContains (s : Finset (Finset ↥(exterior K z))) (hs : s ∈ stars) (u : Finset ↥(exterior K z))
      (hu : u ∈ s) : x ∈ u := by
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp hu).2
  have hImage :
      stars.image (labelStar K z hK x) =
        univ.image (fun G : ↥sectionGraphs =>
          residualTriangleView (graphs G) (hGraphs G) (hOutside G)) := by
    ext p
    simp only [stars, Finset.image_image, Function.comp_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨G, hG, hp⟩
      exact ⟨⟨G, hG⟩, (labelStar_eq_view K z hK G x).symm.trans hp⟩
    · rintro ⟨G, hp⟩
      exact ⟨G.val, G.property, (labelStar_eq_view K z hK G.val x).trans hp⟩
  change stars.card ≤ _
  rw [← Finset.card_image_of_injOn (labelStar_injOn K z hK x stars hContains), hImage]
  exact hLocal

private theorem card_completion_le_of_srg (K : SimpleGraph V) (z : V)
    (hK : K.IsSRGWith 99 14 1 2) :
    Fintype.card (Completion K z) ≤ 10395 ^ 14 * 799811085 ^ 28 := by
  classical
  rw [← Finset.card_univ]
  refine labelled_count_le_of_local_triangle_counts (univ : Finset (Completion K z))
    (pairingCode K z) (triangleCode K z) 799811085 ?_ ?_
    (completion_code_injective K z).injOn ?_ ?_
  · rw [Fintype.card_coe, exterior_card K z hK]
  · simpa only [Finset.card_univ, card_pairing_codes K z hK] using
      Finset.card_le_univ ((univ : Finset (Completion K z)).image (pairingCode K z))
  · intro G _ t ht
    exact triangle_card K z G ht
  · exact card_triangleStars_le K z hK

/-- Number of strongly regular completions for any fixed root data.
The reference graph itself may have arbitrary adjacency entries away
from the root and its neighbours. -/
theorem card_completion_le (K : SimpleGraph V) (z : V) :
    Fintype.card (Completion K z) ≤ 10395 ^ 14 * 799811085 ^ 28 := by
  classical
  cases isEmpty_or_nonempty (Completion K z) with
  | inl hEmpty =>
      rw [Fintype.card_eq_zero_iff.mpr hEmpty]
      exact Nat.zero_le _
  | inr hSome =>
      obtain ⟨base⟩ := hSome
      let e : Completion K z ≃ Completion base.val z :=
        { toFun G := ⟨G.val, G.property.1, agree_of_reference base.property.2 G.property.2⟩
          invFun H := ⟨H.val, H.property.1, fun x y hNear =>
            (base.property.2 x y hNear).trans (H.property.2 x y (by
              simpa only [← agree_fan base.property.2 x, ← agree_fan base.property.2 y] using hNear))⟩
          left_inv G := Subtype.ext rfl
          right_inv H := Subtype.ext rfl }
      rw [Fintype.card_congr e]
      exact card_completion_le_of_srg base.val z base.property.1

end

end FloodAsymmetryRootCount
end

section

/-!
# Relabelling the fixed adjacency entries at a root

The exterior vertices correspond bijectively to nonadjacent pairs of
neighbours. An isomorphism between the two neighbourhood matchings
therefore extends to a relabelling of the full vertex sets.
-/

namespace FloodAsymmetryRootFrame

open Finset FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryRootCount
open FloodAsymmetryPairings

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

abbrev Fan (G : SimpleGraph V) (z : V) := ↥(G.neighborFinset z)
abbrev Outer (G : SimpleGraph V) (z : V) := ↥(exterior G z)

omit [DecidableEq V] in
theorem fan_adj (G : SimpleGraph V) {z : V} (a : Fan G z) : G.Adj z a.val := by
  simpa only [SimpleGraph.mem_neighborFinset] using a.property

private def fanVal (G : SimpleGraph V) (z : V) : Fan G z ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The labels of a vertex, seen as a subset of the fan. -/
def labelsAt (G : SimpleGraph V) (z y : V) : Finset (Fan G z) :=
  univ.filter (fun a => G.Adj y a.val)

omit [DecidableEq V] in
theorem mem_labelsAt (G : SimpleGraph V) (z y : V) (a : Fan G z) :
    a ∈ labelsAt G z y ↔ G.Adj y a.val := by
  simp [labelsAt]

private theorem labelsAt_map_val (G : SimpleGraph V) (z y : V) :
    (labelsAt G z y).map (fanVal G z) = commons G z y := by
  ext a
  rw [Finset.mem_map, mem_commons]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fan_adj G b, (mem_labelsAt G z y b).mp hb⟩
  · rintro ⟨hza, hya⟩
    let b : Fan G z := ⟨a, by simpa only [SimpleGraph.mem_neighborFinset] using hza⟩
    exact ⟨b, (mem_labelsAt G z y b).mpr hya, rfl⟩

private def LabelPair (G : SimpleGraph V) (z : V) (p : Finset (Fan G z)) : Prop :=
  p.card = 2 ∧ ∀ a ∈ p, ∀ b ∈ p, a ≠ b → ¬ G.Adj a.val b.val

private abbrev OuterLabels (G : SimpleGraph V) (z : V) :=
  {p : Finset (Fan G z) // LabelPair G z p}

private theorem labelsAt_pair (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)
    (y : Outer G z) : LabelPair G z (labelsAt G z y.val) := by
  obtain ⟨hz, hy⟩ := (mem_exterior G).mp y.property
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_map (fanVal G z), labelsAt_map_val, exterior_label_card G hG hz hy]
  · intro a ha b hb _ hab
    exact hz (adjacent_common_unique G hG hab (fan_adj G a).symm (fan_adj G b).symm
      ((mem_labelsAt G z y.val a).mp ha).symm ((mem_labelsAt G z y.val b).mp hb).symm)

/-- Every exterior vertex has exactly two neighbour labels. -/
theorem card_labelsAt (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)
    (y : Outer G z) : (labelsAt G z y.val).card = 2 :=
  (labelsAt_pair G z hG y).1

theorem labelsAt_nonadj (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)
    (y : Outer G z) {a b : Fan G z}
    (ha : a ∈ labelsAt G z y.val) (hb : b ∈ labelsAt G z y.val) (hne : a ≠ b) :
    ¬ G.Adj a.val b.val :=
  (labelsAt_pair G z hG y).2 a ha b hb hne

private def outerLabel (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)
    (y : Outer G z) : OuterLabels G z :=
  ⟨labelsAt G z y.val, labelsAt_pair G z hG y⟩

private theorem outerLabel_injective (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2) :
    Function.Injective (outerLabel G z hG) := by
  intro a b he
  have hMap : (labelsAt G z a.val).map (fanVal G z) =
      (labelsAt G z b.val).map (fanVal G z) :=
    congrArg (fun p : OuterLabels G z => p.val.map (fanVal G z)) he
  rw [labelsAt_map_val, labelsAt_map_val] at hMap
  exact Subtype.ext (exterior_label_injective G hG z
    ((mem_exterior G).mp a.property) ((mem_exterior G).mp b.property) hMap)

private theorem outerLabel_surjective (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2) :
    Function.Surjective (outerLabel G z hG) := by
  intro p
  obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp p.property.1
  have ha : a ∈ p.val := by simp [hPair]
  have hb : b ∈ p.val := by simp [hPair]
  have hNot := p.property.2 a ha b hb hab
  have hCommon : (commons G a.val b.val).card = 2 := by
    rw [commons_card, hG.of_not_adj (fun he => hab (Subtype.ext he)) hNot]
  have hz : z ∈ commons G a.val b.val :=
    (mem_commons G).mpr ⟨(fan_adj G a).symm, (fan_adj G b).symm⟩
  have hOther : ((commons G a.val b.val).erase z).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hz, hCommon]
    norm_num
  obtain ⟨y, hy⟩ := hOther
  obtain ⟨hyz, hC⟩ := Finset.mem_erase.mp hy
  obtain ⟨hay, hby⟩ := (mem_commons G).mp hC
  have hzy : ¬ G.Adj z y := by
    intro hAdj
    exact hab (Subtype.ext (adjacent_common_unique G hG hAdj (fan_adj G a) hay.symm
      (fan_adj G b) hby.symm))
  let w : Outer G z := ⟨y, (mem_exterior G).mpr ⟨hyz.symm, hzy⟩⟩
  refine ⟨w, Subtype.ext ?_⟩
  change labelsAt G z w.val = p.val
  have hSub : p.val ⊆ labelsAt G z w.val := by
    intro q hq
    rw [hPair] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with he | he
    · simpa only [he] using (mem_labelsAt G z w.val a).mpr hay.symm
    · simpa only [he] using (mem_labelsAt G z w.val b).mpr hby.symm
  exact (Finset.eq_of_subset_of_card_le hSub (by
    rw [(labelsAt_pair G z hG w).1, p.property.1])).symm

private def outerLabelEquiv (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2) :
    Outer G z ≃ OuterLabels G z :=
  Equiv.ofBijective (outerLabel G z hG)
    ⟨outerLabel_injective G z hG, outerLabel_surjective G z hG⟩

theorem labelsAt_injective (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2) :
    Function.Injective (fun y : Outer G z => labelsAt G z y.val) :=
  fun _ _ h => outerLabel_injective G z hG (Subtype.ext h)

/-- Every nonadjacent pair in the fan labels an exterior vertex. -/
theorem exists_outer_with_labels (G : SimpleGraph V) (z : V) (hG : G.IsSRGWith 99 14 1 2)
    (a b : Fan G z) (hne : a ≠ b) (hNot : ¬ G.Adj a.val b.val) :
    ∃ y : Outer G z, labelsAt G z y.val = {a, b} := by
  have hPair : LabelPair G z {a, b} := by
    refine ⟨Finset.card_pair hne, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hNot
    · exact fun h => hNot h.symm
    · exact (huv rfl).elim
  obtain ⟨y, hy⟩ := outerLabel_surjective G z hG ⟨{a, b}, hPair⟩
  exact ⟨y, congrArg Subtype.val hy⟩

private abbrev fanGraph (G : SimpleGraph V) (z : V) : SimpleGraph (Fan G z) :=
  G.induce (↑(G.neighborFinset z) : Set V)

/-- Isomorphism between the two induced neighbourhood graphs. -/
abbrev FanIso (G K : SimpleGraph V) (x z : V) :=
  fanGraph G x ≃g fanGraph K z

private def transportLabels (G K : SimpleGraph V) (x z : V) (f : FanIso G K x z) :
    OuterLabels G x ≃ OuterLabels K z := by
  refine Equiv.subtypeEquiv f.toEquiv.finsetCongr (fun p => ?_)
  change LabelPair G x p ↔ LabelPair K z (p.map f.toEquiv.toEmbedding)
  constructor
  · rintro ⟨hCard, hNonadj⟩
    refine ⟨(Finset.card_map _).trans hCard, ?_⟩
    intro a ha b hb hab hAdj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact hNonadj u hu v hv (fun he => hab (congrArg f he)) (f.map_adj_iff.mp hAdj)
  · rintro ⟨hCard, hNonadj⟩
    refine ⟨(Finset.card_map f.toEquiv.toEmbedding).symm.trans hCard, ?_⟩
    intro a ha b hb hab hAdj
    exact hNonadj (f a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      (f b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      (fun he => hab (f.injective he)) (f.map_adj_iff.mpr hAdj)

/-- Transport exterior vertices by transporting their two fan labels. -/
def relabelOuter (G K : SimpleGraph V) (x z : V) (hG : G.IsSRGWith 99 14 1 2)
    (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) : Outer G x ≃ Outer K z :=
  (outerLabelEquiv G x hG).trans
    ((transportLabels G K x z f).trans (outerLabelEquiv K z hK).symm)

theorem relabelOuter_labels (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z)
    (y : Outer G x) :
    labelsAt K z (relabelOuter G K x z hG hK f y).val =
      (labelsAt G x y.val).map f.toEquiv.toEmbedding :=
  congrArg Subtype.val ((outerLabelEquiv K z hK).apply_symm_apply
    (transportLabels G K x z f (outerLabelEquiv G x hG y)))

private theorem relabelOuter_adj (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z)
    (a : Fan G x) (y : Outer G x) :
    G.Adj a.val y.val ↔ K.Adj (f a).val (relabelOuter G K x z hG hK f y).val := by
  calc
    G.Adj a.val y.val ↔ a ∈ labelsAt G x y.val :=
      ⟨fun h => (mem_labelsAt G x y.val a).mpr h.symm,
        fun h => ((mem_labelsAt G x y.val a).mp h).symm⟩
    _ ↔ f a ∈ labelsAt K z (relabelOuter G K x z hG hK f y).val := by
      rw [relabelOuter_labels]
      exact ⟨fun h => Finset.mem_map.mpr ⟨a, h, rfl⟩, fun h => by
        obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h
        exact f.injective he ▸ hb⟩
    _ ↔ _ := ⟨fun h => ((mem_labelsAt K z _ (f a)).mp h).symm,
      fun h => (mem_labelsAt K z _ (f a)).mpr h.symm⟩

/-- The root, its neighbors and its exterior as a disjoint sum. -/
abbrev Parts (G : SimpleGraph V) (x : V) := Unit ⊕ (Fan G x ⊕ Outer G x)

private def fromParts (G : SimpleGraph V) (x : V) : Parts G x → V
  | Sum.inl _ => x
  | Sum.inr (Sum.inl a) => a.val
  | Sum.inr (Sum.inr y) => y.val

private def toParts (G : SimpleGraph V) (x y : V) : Parts G x :=
  if hy : y = x then Sum.inl () else
    if h : G.Adj x y then Sum.inr (Sum.inl ⟨y, by simpa only [SimpleGraph.mem_neighborFinset] using h⟩)
    else Sum.inr (Sum.inr ⟨y, (mem_exterior G).mpr ⟨fun he => hy he.symm, h⟩⟩)

/-- Recover a vertex from its position in the rooted partition. -/
def vertexParts (G : SimpleGraph V) (x : V) : Parts G x ≃ V where
  toFun := fromParts G x
  invFun := toParts G x
  left_inv := by
    rintro (⟨⟩ | (a | y))
    · simp [toParts, fromParts]
    · simp [toParts, fromParts, (fan_adj G a).ne', fan_adj G a]
    · obtain ⟨hne, hNot⟩ := (mem_exterior G).mp y.property
      simp [toParts, fromParts, hne.symm, hNot]
  right_inv := by
    intro y
    by_cases h : y = x
    · simp [toParts, fromParts, h]
    · by_cases hAdj : G.Adj x y <;> simp [toParts, fromParts, h, hAdj]

theorem vertexParts_root (G : SimpleGraph V) (z : V) :
    vertexParts G z (.inl ()) = z := rfl

theorem vertexParts_fan (G : SimpleGraph V) (z : V) (a : Fan G z) :
    vertexParts G z (.inr (.inl a)) = a.val := rfl

theorem vertexParts_outer (G : SimpleGraph V) (z : V) (x : Outer G z) :
    vertexParts G z (.inr (.inr x)) = x.val := rfl

private def relabelParts (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) :
    Parts G x ≃ Parts K z :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr f.toEquiv (relabelOuter G K x z hG hK f))

/-- The vertex relabelling extending the selected root and fan isomorphism. -/
def relabelVertices (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) : V ≃ V :=
  ((vertexParts G x).symm.trans (relabelParts G K x z hG hK f)).trans (vertexParts K z)

theorem relabelVertices_root (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) :
    relabelVertices G K x z hG hK f x = z := by
  change relabelVertices G K x z hG hK f (vertexParts G x (Sum.inl ())) =
    vertexParts K z (Sum.inl ())
  simp [relabelVertices, relabelParts]

theorem relabelVertices_fan (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2)
    (f : FanIso G K x z) (a : Fan G x) :
    relabelVertices G K x z hG hK f a.val = (f a).val := by
  change relabelVertices G K x z hG hK f (vertexParts G x (Sum.inr (Sum.inl a))) =
    vertexParts K z (Sum.inr (Sum.inl (f a)))
  simp [relabelVertices, relabelParts]

theorem relabelVertices_outer (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2)
    (f : FanIso G K x z) (u : Outer G x) :
    relabelVertices G K x z hG hK f u.val = (relabelOuter G K x z hG hK f u).val := by
  change relabelVertices G K x z hG hK f (vertexParts G x (Sum.inr (Sum.inr u))) =
    vertexParts K z (Sum.inr (Sum.inr (relabelOuter G K x z hG hK f u)))
  simp [relabelVertices, relabelParts]

private theorem relabelParts_adj (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z)
    (s t : Parts G x)
    (hNear : z = vertexParts K z (relabelParts G K x z hG hK f s) ∨
      z = vertexParts K z (relabelParts G K x z hG hK f t) ∨
      K.Adj z (vertexParts K z (relabelParts G K x z hG hK f s)) ∨
      K.Adj z (vertexParts K z (relabelParts G K x z hG hK f t))) :
    G.Adj (vertexParts G x s) (vertexParts G x t) ↔
      K.Adj (vertexParts K z (relabelParts G K x z hG hK f s))
        (vertexParts K z (relabelParts G K x z hG hK f t)) := by
  rcases s with ⟨⟩ | (a | y) <;> rcases t with ⟨⟩ | (b | w)
  · change G.Adj x x ↔ K.Adj z z
    simp
  · change G.Adj x b.val ↔ K.Adj z (f b).val
    exact iff_of_true (fan_adj G b) (fan_adj K (f b))
  · change G.Adj x w.val ↔ K.Adj z (relabelOuter G K x z hG hK f w).val
    exact iff_of_false ((mem_exterior G).mp w.property).2
      ((mem_exterior K).mp (relabelOuter G K x z hG hK f w).property).2
  · change G.Adj a.val x ↔ K.Adj (f a).val z
    exact iff_of_true (fan_adj G a).symm (fan_adj K (f a)).symm
  · exact f.map_adj_iff.symm
  · exact relabelOuter_adj G K x z hG hK f a w
  · change G.Adj y.val x ↔ K.Adj (relabelOuter G K x z hG hK f y).val z
    refine iff_of_false (fun h => ((mem_exterior G).mp y.property).2 h.symm) ?_
    intro h
    exact ((mem_exterior K).mp (relabelOuter G K x z hG hK f y).property).2 h.symm
  · exact ⟨fun h => ((relabelOuter_adj G K x z hG hK f b y).mp h.symm).symm,
      fun h => ((relabelOuter_adj G K x z hG hK f b y).mpr h.symm).symm⟩
  · let u := relabelOuter G K x z hG hK f y
    let v := relabelOuter G K x z hG hK f w
    change z = u.val ∨ z = v.val ∨ K.Adj z u.val ∨ K.Adj z v.val at hNear
    obtain ⟨hzu, hu⟩ := (mem_exterior K).mp u.property
    obtain ⟨hzv, hv⟩ := (mem_exterior K).mp v.property
    tauto

theorem agreeNear_relabel (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) :
    AgreeNear K (G.comap (relabelVertices G K x z hG hK f).symm) z := by
  let forward := (relabelParts G K x z hG hK f).trans (vertexParts K z)
  let e := relabelVertices G K x z hG hK f
  have hInv (s : Parts G x) : e.symm (forward s) = vertexParts G x s := by
    have hMap : e (vertexParts G x s) = forward s := by
      simp [e, forward, relabelVertices]
    rw [← hMap, e.symm_apply_apply]
  intro u v hNear
  obtain ⟨s, rfl⟩ := forward.surjective u
  obtain ⟨t, rfl⟩ := forward.surjective v
  change K.Adj (forward s) (forward t) ↔ G.Adj (e.symm (forward s)) (e.symm (forward t))
  rw [hInv s, hInv t]
  exact (relabelParts_adj G K x z hG hK f s t hNear).symm

omit [DecidableEq V] in
private theorem srg_comap (G : SimpleGraph V) (e : V ≃ V)
    (h : G.IsSRGWith 99 14 1 2) : (G.comap e).IsSRGWith 99 14 1 2 := by
  have hCommon (u v : V) :
      Fintype.card ((G.comap e).commonNeighbors u v) =
        Fintype.card (G.commonNeighbors (e u) (e v)) :=
    Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  refine ⟨h.card, ?_, ?_, ?_⟩
  · intro v
    have hDegree : Fintype.card ((G.comap e).neighborSet v) = Fintype.card (G.neighborSet (e v)) :=
      Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hDegree
    exact hDegree.trans (h.regular (e v))
  · intro u v huv
    exact (hCommon u v).trans (h.of_adj (e u) (e v) huv)
  · intro u v hne huv
    exact (hCommon u v).trans (h.of_not_adj (fun he => hne (e.injective he)) huv)

/-- A graph relabelled into the fixed root data of the reference graph. -/
def normalize (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (f : FanIso G K x z) :
    Completion K z :=
  ⟨G.comap (relabelVertices G K x z hG hK f).symm, srg_comap G _ hG,
    agreeNear_relabel G K x z hG hK f⟩

theorem normalize_adj_relabelOuter (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2)
    (f : FanIso G K x z) (u v : Outer G x) :
    (normalize G K x z hG hK f).val.Adj (relabelOuter G K x z hG hK f u).val
      (relabelOuter G K x z hG hK f v).val ↔ G.Adj u.val v.val := by
  simp only [normalize, SimpleGraph.comap_adj, ← relabelVertices_outer G K x z hG hK f,
    Equiv.symm_apply_apply]

private theorem fanMate_existsUnique (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2)
    (x : V) (a : Fan G x) : ∃! b : Fan G x, G.Adj a.val b.val := by
  obtain ⟨b, hb, hUnique⟩ := local_matching G h (fan_adj G a)
  let w : Fan G x := ⟨b, by simpa only [SimpleGraph.mem_neighborFinset] using hb.1⟩
  exact ⟨w, hb.2, fun v hv => Subtype.ext (hUnique v.val ⟨fan_adj G v, hv⟩)⟩

/-- The perfect pairing induced on the neighbours of the root. -/
def fanPairing (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2) (x : V) : Pairing (Fan G x) := by
  let partner (a : Fan G x) := Classical.choose (fanMate_existsUnique G h x a)
  have hadj (a : Fan G x) : G.Adj a.val (partner a).val :=
    (Classical.choose_spec (fanMate_existsUnique G h x a)).1
  refine ⟨partner, fun a => ?_, fun a he => (hadj a).ne' (congrArg Subtype.val he)⟩
  exact ((Classical.choose_spec (fanMate_existsUnique G h x (partner a))).2 a (hadj a).symm).symm

theorem fanPairing_adj (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2)
    (x : V) (a b : Fan G x) : G.Adj a.val b.val ↔ (fanPairing G h x).partner a = b := by
  let spec := Classical.choose_spec (fanMate_existsUnique G h x a)
  exact ⟨fun hAdj => (spec.2 b hAdj).symm, fun he => he ▸ spec.1⟩

private theorem fanCoords_exists (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∃ e : Fin 7 × Bool ≃ Fan G x, ∀ i b, (fanPairing G h x).partner (e (i, b)) = e (i, !b) := by
  apply Pairing.exists_pair_coordinates
  rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, h.regular x]

/-- Identify each fan vertex by its pair index and an orientation bit. -/
def fanCoords (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2) (x : V) : Fin 7 × Bool ≃ Fan G x :=
  Classical.choose (fanCoords_exists G h x)

theorem fanCoords_partner (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2)
    (x : V) (i : Fin 7) (b : Bool) :
    (fanPairing G h x).partner (fanCoords G h x (i, b)) = fanCoords G h x (i, !b) :=
  (Classical.choose_spec (fanCoords_exists G h x)) i b

private theorem fanCoords_adj (G : SimpleGraph V) (h : G.IsSRGWith 99 14 1 2)
    (x : V) (a b : Fin 7 × Bool) :
    G.Adj (fanCoords G h x a).val (fanCoords G h x b).val ↔ (a.1, !a.2) = b := by
  obtain ⟨i, bit⟩ := a
  rw [fanPairing_adj G h x]
  rw [fanCoords_partner]
  exact (fanCoords G h x).injective.eq_iff

/-- Each index represents exactly one adjacent pair in the root neighbourhood. -/
theorem exists_fan_group_index_iff (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V) :
    ∃ group : V → Fin 7, ∀ {a b : V}, G.Adj z a → G.Adj z b →
      (group a = group b ↔ a = b ∨ G.Adj a b) := by
  let e := fanCoords G hG z
  let group (u : V) : Fin 7 :=
    if hu : G.Adj z u then (e.symm ⟨u, (SimpleGraph.mem_neighborFinset G z u).mpr hu⟩).1 else 0
  refine ⟨group, ?_⟩
  intro a b ha hb
  let u : Fan G z := ⟨a, (SimpleGraph.mem_neighborFinset G z a).mpr ha⟩
  let v : Fan G z := ⟨b, (SimpleGraph.mem_neighborFinset G z b).mpr hb⟩
  let x := e.symm u
  let y := e.symm v
  have hIndex : group a = group b ↔ x.1 = y.1 := by
    simp only [group, dif_pos ha, dif_pos hb, x, y, u, v]
  have hAdj : G.Adj a b ↔ (x.1, !x.2) = y := by
    have hx : e x = u := e.apply_symm_apply u
    have hy : e y = v := e.apply_symm_apply v
    have h := fanCoords_adj G hG z x y
    change G.Adj (e x).val (e y).val ↔ _ at h
    simpa only [hx, hy] using h
  constructor
  · intro hSame
    by_cases hne : a = b
    · exact Or.inl hne
    have hFirst := hIndex.mp hSame
    have hBit : x.2 ≠ y.2 := fun he =>
      hne (congrArg Subtype.val (e.symm.injective (show x = y from Prod.ext hFirst he)))
    have hFlip : (!x.2) = y.2 := by
      cases hx : x.2 <;> cases hy : y.2 <;> simp_all
    exact Or.inr (hAdj.mpr (Prod.ext hFirst hFlip))
  · rintro (he | h)
    · exact congrArg group he
    · have he := congrArg Prod.fst (hAdj.mp h)
      exact hIndex.mpr he

/-- Index the pairs of the root neighbourhood. Distinct nonadjacent
neighbours have different indices. -/
theorem exists_fan_group_index (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2) (z : V) :
    ∃ group : V → Fin 7, ∀ {a b : V}, G.Adj z a → G.Adj z b → a ≠ b →
      ¬ G.Adj a b → group a ≠ group b := by
  obtain ⟨group, hGroup⟩ := exists_fan_group_index_iff G hG z
  exact ⟨group, fun ha hb hne hNot hSame => ((hGroup ha hb).mp hSame).elim hne hNot⟩

private theorem residual_group_degree_le_one_of_label (G : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) {z x a : V} (hNot : ¬ G.Adj z x)
    (group : V → Fin 7)
    (hGroup : ∀ {u v : V}, G.Adj z u → G.Adj z v → (group u = group v ↔ u = v ∨ G.Adj u v))
    (ha : a ∈ commons G z x) :
    (∑ b ∈ univ.filter (fun b => group b = group a),
      ((residualNeighbors G z x).filter (fun y => b ∈ commons G z y)).card) ≤ 1 := by
  let degree (b : V) := ((residualNeighbors G z x).filter (fun y => b ∈ commons G z y)).card
  obtain ⟨hza, hxa⟩ := (mem_commons G).mp ha
  obtain ⟨mate, hMate, hUnique⟩ := local_matching G hG hza
  let labels := univ.filter (fun b => group b = group a)
  have hMem : mate ∈ labels :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hGroup hMate.1 hza).mpr (Or.inr hMate.2.symm)⟩
  have hZero (b : V) (hb : b ∈ labels) (hne : b ≠ mate) : degree b = 0 := by
    apply residualNeighbors_label_degree_eq_zero G
    by_cases hzb : G.Adj z b
    · right
      rcases (hGroup hzb hza).mp (Finset.mem_filter.mp hb).2 with he | hAdj
      · exact he.symm ▸ hxa
      · exact (hne (hUnique b ⟨hzb, hAdj.symm⟩)).elim
    · exact Or.inl hzb
  change (∑ b ∈ labels, degree b) ≤ 1
  rw [Finset.sum_eq_single_of_mem mate hMem hZero]
  exact residualNeighbors_label_degree_le_one_of_fan_edge G hG hNot ha hMate.1 hMate.2

/-- The two groups meeting the centre's labels each contribute at most one
copy to its residual row. -/
theorem exists_fan_groups_of_exterior (G : SimpleGraph V) (hG : G.IsSRGWith 99 14 1 2)
    {z x : V} (hzx : z ≠ x) (hNot : ¬ G.Adj z x) :
    ∃ group : V → Fin 7, (∀ {a b : V}, G.Adj z a → G.Adj z b →
        (group a = group b ↔ a = b ∨ G.Adj a b)) ∧
      ∃ small : Finset (Fin 7), small.card = 2 ∧ ∀ i ∈ small,
        (∑ a ∈ univ.filter (fun a => group a = i),
          ((residualNeighbors G z x).filter (fun y => a ∈ commons G z y)).card) ≤ 1 := by
  obtain ⟨group, hGroup⟩ := exists_fan_group_index_iff G hG z
  obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp (exterior_label_card G hG hzx hNot)
  have ha : a ∈ commons G z x := by simp [hPair]
  have hb : b ∈ commons G z x := by simp [hPair]
  obtain ⟨hza, hxa⟩ := (mem_commons G).mp ha
  obtain ⟨hzb, hxb⟩ := (mem_commons G).mp hb
  have hDiff : group a ≠ group b := by
    intro hSame
    rcases (hGroup hza hzb).mp hSame with he | hAdj
    · exact hab he
    · exact hzx (adjacent_common_unique G hG hAdj hza.symm hzb.symm hxa.symm hxb.symm)
  refine ⟨group, @hGroup, {group a, group b}, Finset.card_pair hDiff, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact residual_group_degree_le_one_of_label G hG hNot group @hGroup ha
  · exact residual_group_degree_le_one_of_label G hG hNot group @hGroup hb

/-- A permutation of the seven pairs and a choice of orientation in each. -/
abbrev FanOrder := Equiv.Perm (Fin 7) × (Fin 7 → Bool)

theorem card_fanOrder : Fintype.card FanOrder = 2 ^ 7 * Nat.factorial 7 := by
  simp [FanOrder, Fintype.card_perm, mul_comm]

private def toggle (flip bit : Bool) : Bool := if flip then !bit else bit

private theorem toggle_twice (flip bit : Bool) : toggle flip (toggle flip bit) = bit := by
  cases flip <;> cases bit <;> rfl

private theorem toggle_not (flip bit : Bool) : toggle flip (!bit) = !(toggle flip bit) := by
  cases flip <;> cases bit <;> rfl

private theorem toggle_false (flip : Bool) : toggle flip false = flip := by
  cases flip <;> rfl

private def orderedFan (q : FanOrder) : Equiv.Perm (Fin 7 × Bool) where
  toFun a := (q.1 a.1, toggle (q.2 a.1) a.2)
  invFun a := let i := q.1.symm a.1; (i, toggle (q.2 i) a.2)
  left_inv := by rintro ⟨i, b⟩; simp [toggle_twice]
  right_inv := by rintro ⟨i, b⟩; simp [toggle_twice]

private theorem orderedFan_flip (q : FanOrder) (a : Fin 7 × Bool) :
    orderedFan q (a.1, !a.2) = ((orderedFan q a).1, !(orderedFan q a).2) :=
  Prod.ext rfl (toggle_not _ _)

private theorem orderedFan_injective : Function.Injective orderedFan := by
  intro p q he
  have hAt (i : Fin 7) : (p.1 i, p.2 i) = (q.1 i, q.2 i) := by
    have h := congrArg (fun e : Equiv.Perm (Fin 7 × Bool) => e (i, false)) he
    change (p.1 i, toggle (p.2 i) false) = (q.1 i, toggle (q.2 i) false) at h
    simpa only [toggle_false] using h
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (hAt i))
    (funext fun i => congrArg Prod.snd (hAt i))

private def orderedFanIso (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (q : FanOrder) : FanIso G K x z where
  toEquiv := (fanCoords G hG x).symm.trans ((orderedFan q).trans (fanCoords K hK z))
  map_rel_iff' := by
    intro a b
    obtain ⟨u, rfl⟩ := (fanCoords G hG x).surjective a
    obtain ⟨v, rfl⟩ := (fanCoords G hG x).surjective b
    simp only [fanGraph, SimpleGraph.induce_adj, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [fanCoords_adj K hK z, fanCoords_adj G hG x, ← orderedFan_flip q u]
    exact (orderedFan q).injective.eq_iff

/-- Distinct choices of the seven pair positions and their orientations
give distinct fan isomorphisms. -/
def fanIsomorphisms (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) :
    FanOrder ↪ FanIso G K x z :=
  ⟨orderedFanIso G K x z hG hK, by
    intro p q he
    apply orderedFan_injective
    apply Equiv.ext
    intro u
    apply (fanCoords K hK z).injective
    have h := congrArg (fun f : FanIso G K x z => f (fanCoords G hG x u)) he
    simpa only [orderedFanIso, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply] using h⟩

/-- The permutation of the seven pair indices in an ordered fan relabelling. -/
theorem fanIsomorphisms_group (G K : SimpleGraph V) (x z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (q : FanOrder) (a : Fan G x) :
    ((fanCoords K hK z).symm (fanIsomorphisms G K x z hG hK q a)).1 =
      q.1 ((fanCoords G hG x).symm a).1 := by
  change ((fanCoords K hK z).symm
    (fanCoords K hK z (orderedFan q ((fanCoords G hG x).symm a)))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

end

end FloodAsymmetryRootFrame
end

section

/-!
# The graph-level upper bound on asymmetric classes

Each class supplies a different completion for each choice of a vertex
and an ordering of its seven neighbour pairs. Equality of two images
gives an isomorphism of the original graphs, and asymmetry then recovers
the original choices.
-/

namespace FloodAsymmetryClassCount

open FloodAsymmetryCount FloodAsymmetryRootCount FloodAsymmetryRootFrame

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

/-- An asymmetric graph has a single automorphism. -/
def Asymmetric (G : SimpleGraph V) : Prop :=
  Subsingleton (G ≃g G)

/-- The asymmetric strongly regular graphs on the fixed vertex type. -/
abbrev AsymmetricSRG (V : Type*) [Fintype V] :=
  {G : SimpleGraph V // G.IsSRGWith 99 14 1 2 ∧ Asymmetric G}

def isoSetoid (V : Type*) [Fintype V] : Setoid (AsymmetricSRG V) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun G => ⟨SimpleGraph.Iso.refl (G := G.val)⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Isomorphism classes, with the vertex labels forgotten. -/
abbrev Classes (V : Type*) [Fintype V] :=
  Quotient (isoSetoid V)

instance (V : Type*) [Fintype V] : Fintype (Classes V) :=
  Fintype.ofFinite _

private def representative (c : Classes V) : AsymmetricSRG V :=
  c.out

private def chosenRelabel (G K : SimpleGraph V) (z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) (p : V × FanOrder) : V ≃ V :=
  relabelVertices G K p.1 z hG hK (fanIsomorphisms G K p.1 z hG hK p.2)

private theorem chosenRelabel_injective (G K : SimpleGraph V) (z : V)
    (hG : G.IsSRGWith 99 14 1 2) (hK : K.IsSRGWith 99 14 1 2) :
    Function.Injective (chosenRelabel G K z hG hK) := by
  rintro ⟨x, p⟩ ⟨y, q⟩ he
  have hRoot (v : V) (s : FanOrder) : chosenRelabel G K z hG hK (v, s) v = z :=
    relabelVertices_root G K v z hG hK (fanIsomorphisms G K v z hG hK s)
  have hxy : x = y := (chosenRelabel G K z hG hK (x, p)).injective (by
    rw [hRoot x p, he, hRoot y q])
  subst y
  have hFan : fanIsomorphisms G K x z hG hK p = fanIsomorphisms G K x z hG hK q := by
    apply RelIso.ext
    intro a
    apply Subtype.ext
    have hAt := congrArg (fun e : V ≃ V => e a.val) he
    simpa only [chosenRelabel, relabelVertices_fan] using hAt
  exact Prod.ext rfl ((fanIsomorphisms G K x z hG hK).injective hFan)

omit [Fintype V] [DecidableEq V] in
private def iso_of_equal_comaps {G H : SimpleGraph V} (e f : V ≃ V)
    (he : G.comap e.symm = H.comap f.symm) : G ≃g H where
  toEquiv := e.trans f.symm
  map_rel_iff' := by
    intro a b
    have h := congrArg (fun L : SimpleGraph V => L.Adj (e a) (e b)) he
    simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply, Equiv.trans_apply] using
      (iff_of_eq h).symm

private def chosenCompletion (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (c : Classes V) (p : V × FanOrder) : Completion K z :=
  normalize (representative c).val K p.1 z (representative c).property.1 hK
    (fanIsomorphisms (representative c).val K p.1 z (representative c).property.1 hK p.2)

/-- Normalize graphs from distinct asymmetric classes into the same frame.
The roots and fan orderings survive in the normalized graph. -/
def completionEncodingOf (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    {C : Type*} (rep : C → AsymmetricSRG V)
    (hRep : Function.Injective (fun c => Quotient.mk (isoSetoid V) (rep c))) :
    (C × (V × FanOrder)) ↪ Completion K z :=
  ⟨fun p => normalize (rep p.1).val K p.2.1 z (rep p.1).property.1 hK
      (fanIsomorphisms (rep p.1).val K p.2.1 z (rep p.1).property.1 hK p.2.2), by
    rintro ⟨c, p⟩ ⟨d, q⟩ he
    let e := chosenRelabel (rep c).val K z (rep c).property.1 hK p
    let f := chosenRelabel (rep d).val K z (rep d).property.1 hK q
    have hGraphs : (rep c).val.comap e.symm = (rep d).val.comap f.symm :=
      congrArg Subtype.val he
    let iso := iso_of_equal_comaps e f hGraphs
    have hc : c = d := hRep (Quotient.sound (show Nonempty ((rep c).val ≃g (rep d).val) from ⟨iso⟩))
    subst d
    letI : Subsingleton ((rep c).val ≃g (rep c).val) := (rep c).property.2
    have hAuto : iso = SimpleGraph.Iso.refl (G := (rep c).val) := Subsingleton.elim _ _
    have hRelabel : e = f := by
      apply Equiv.ext
      intro v
      apply f.symm.injective
      rw [f.symm_apply_apply]
      exact congrArg (fun a : (rep c).val ≃g (rep c).val => a v) hAuto
    exact Prod.ext rfl (chosenRelabel_injective _ _ z _ hK hRelabel)⟩

/-- All chosen roots and fan orderings of all classes fit injectively
into the completions of one fixed reference frame. -/
def completionEncoding (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2) :
    (Classes V × (V × FanOrder)) ↪ Completion K z :=
  completionEncodingOf K z hK representative (fun _ _ h => by
    simpa only [representative, Quotient.out_eq] using h)

/-- One chosen root per asymmetric class supplies a full set of fan orderings
even when a property of the completion is available only at that root. -/
theorem card_selected_with_one_root_mul_fanOrder_le (K : SimpleGraph V) (z : V)
    (hK : K.IsSRGWith 99 14 1 2) {C : Type*} [Finite C] (rep : C → AsymmetricSRG V)
    (hRep : Function.Injective (fun c => Quotient.mk (isoSetoid V) (rep c)))
    (root : C → V) (P : Completion K z → Prop)
    (hAccept : ∀ c q, P (normalize (rep c).val K (root c) z (rep c).property.1 hK
      (fanIsomorphisms (rep c).val K (root c) z (rep c).property.1 hK q))) :
    Nat.card C * (2 ^ 7 * Nat.factorial 7) ≤ Nat.card {G : Completion K z // P G} := by
  let encode (p : C × FanOrder) : {G : Completion K z // P G} :=
    ⟨completionEncodingOf K z hK rep hRep (p.1, root p.1, p.2), hAccept p.1 p.2⟩
  have hEncode : Function.Injective encode := by
    intro p q he
    have he' := (completionEncodingOf K z hK rep hRep).injective (congrArg Subtype.val he)
    exact Prod.ext (congrArg (fun a : C × (V × FanOrder) => a.1) he')
      (congrArg (fun a : C × (V × FanOrder) => a.2.2) he')
  have h := Nat.card_le_card_of_injective encode hEncode
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := FanOrder), card_fanOrder] at h

/-- Count all chosen relabellings of every asymmetric class against the
bound on one common frame. The empty family is included. -/
theorem card_classes_mul_le_of_completion_cap (V : Type*) [Fintype V] [DecidableEq V]
    (cap : ℕ) (hCap : ∀ (K : SimpleGraph V) (z : V), K.IsSRGWith 99 14 1 2 →
      Fintype.card (Completion K z) ≤ cap) :
    Fintype.card (Classes V) * 63866880 ≤ cap := by
  classical
  cases isEmpty_or_nonempty (Classes V) with
  | inl hEmpty =>
      rw [Fintype.card_eq_zero_iff.mpr hEmpty, zero_mul]
      exact Nat.zero_le _
  | inr hSome =>
      obtain ⟨c⟩ := hSome
      let K := (representative c).val
      have hK : K.IsSRGWith 99 14 1 2 := (representative c).property.1
      obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hK.card]; norm_num)
      have hCodes : Fintype.card (Classes V × (V × FanOrder)) ≤ Fintype.card (Completion K z) :=
        Fintype.card_le_of_injective _ (completionEncoding K z hK).injective
      have hFactor : 99 * (2 ^ 7 * Nat.factorial 7) = 63866880 := by norm_num [Nat.factorial]
      rw [Fintype.card_prod, Fintype.card_prod, hK.card, card_fanOrder, hFactor] at hCodes
      exact hCodes.trans (hCap K z hK)

private def chosenCompletionIso (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)
    (c : Classes V) (p : V × FanOrder) :
    (representative c).val ≃g (chosenCompletion K z hK c p).val where
  toEquiv := chosenRelabel (representative c).val K z (representative c).property.1 hK p
  map_rel_iff' := by
    intro a b
    simp only [chosenCompletion, FloodAsymmetryRootFrame.normalize, chosenRelabel,
      SimpleGraph.comap_adj, Equiv.symm_apply_apply]

/-- A relabelling-invariant restriction can be imposed on both sides of
the normalization count. Other classes need not satisfy it. -/
theorem card_selected_classes_mul_le_of_completion_cap (V : Type*) [Fintype V] [DecidableEq V]
    (selected : Classes V → Prop) (P : SimpleGraph V → Prop)
    (hIso : ∀ {G H : SimpleGraph V}, (G ≃g H) → P G → P H)
    (hSelect : ∀ G : AsymmetricSRG V, selected (Quotient.mk (isoSetoid V) G) → P G.val)
    (cap : ℕ) (hCap : ∀ (K : SimpleGraph V) (z : V), K.IsSRGWith 99 14 1 2 →
      Nat.card {G : Completion K z // P G.val} ≤ cap) :
    Nat.card {c : Classes V // selected c} * 63866880 ≤ cap := by
  classical
  let Ch := {c : Classes V // selected c}
  change Nat.card Ch * 63866880 ≤ cap
  cases isEmpty_or_nonempty Ch with
  | inl hEmpty =>
      rw [Nat.card_eq_zero.mpr (Or.inl hEmpty), zero_mul]
      exact Nat.zero_le _
  | inr hSome =>
      obtain ⟨c⟩ := hSome
      let K := (representative c.val).val
      have hK : K.IsSRGWith 99 14 1 2 := (representative c.val).property.1
      obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hK.card]; norm_num)
      let Comp := {G : Completion K z // P G.val}
      let encode (p : Ch × (V × FanOrder)) : Comp :=
        ⟨completionEncoding K z hK (p.1.val, p.2), by
          have hp : P (representative p.1.val).val := hSelect _ (by
            simpa only [representative, Quotient.out_eq] using p.1.property)
          exact hIso (chosenCompletionIso K z hK p.1.val p.2) hp⟩
      have hInjective : Function.Injective encode := by
        intro p q he
        have hpq : (p.1.val, p.2) = (q.1.val, q.2) := (completionEncoding K z hK).injective
          (congrArg (fun G : Comp => G.val) he)
        have hFirst := congrArg Prod.fst hpq
        have hSecond := congrArg Prod.snd hpq
        exact Prod.ext (Subtype.ext hFirst) hSecond
      letI : Fintype Ch := Fintype.ofFinite _
      letI : Fintype Comp := Fintype.ofFinite _
      have hCodes := Fintype.card_le_of_injective encode hInjective
      have hFactor : 99 * (2 ^ 7 * Nat.factorial 7) = 63866880 := by norm_num [Nat.factorial]
      rw [Fintype.card_prod, Fintype.card_prod, hK.card, card_fanOrder, hFactor] at hCodes
      have hBound : Nat.card Comp ≤ cap := hCap K z hK
      rw [Nat.card_eq_fintype_card] at hBound ⊢
      exact hCodes.trans hBound

theorem card_classes_mul_le (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (Classes V) * 63866880 ≤ 10395 ^ 14 * 799811085 ^ 28 :=
  card_classes_mul_le_of_completion_cap V _ (fun K z _ => card_completion_le K z)

/-- The integer upper bound on the number of asymmetric classes. -/
theorem card_classes_le (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (Classes V) ≤ (10395 ^ 14 * 799811085 ^ 28) / 63866880 :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (card_classes_mul_le V)

/-- Asymmetric SRG(99,14,1,2) has fewer than 5.2 times 10^297 classes. -/
theorem card_classes_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (Classes V) < 52 * 10 ^ 296 :=
  asymmetry_count_lt_of_slot_capacity _ _ (card_classes_mul_le V) le_rfl

end

end FloodAsymmetryClassCount
end
