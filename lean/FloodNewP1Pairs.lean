/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
The local two-factor argument, at the level of actual two-point labels.
The SRG bridge must establish the unique partner at each pure endpoint and
the prohibition on an adjacent pair sharing both endpoints.
-/

namespace FloodNewP1Pairs

open Finset

/-- Unique partners at two pure endpoints, with no double overlap, give degree two. -/
theorem pair_partner_degree_two {ι π : Type*}
    [DecidableEq ι] [DecidableEq π]
    (W : Finset ι) (label : ι → Finset π) (Adj : ι → ι → Prop)
    [DecidableRel Adj] (w : ι)
    (hlabel : (label w).card = 2)
    (hpartner : ∀ p ∈ label w, ∃! v, v ∈ W ∧ Adj w v ∧ p ∈ label v)
    (hoverlap : ∀ v ∈ W, Adj w v →
      ∀ p ∈ label w, ∀ q ∈ label w, p ∈ label v → q ∈ label v → p = q) :
    (W.filter (fun v => Adj w v ∧ ∃ p ∈ label w, p ∈ label v)).card = 2 := by
  obtain ⟨p, q, hpq, hl⟩ := card_eq_two.mp hlabel
  have hp : p ∈ label w := by rw [hl]; simp
  have hq : q ∈ label w := by rw [hl]; simp
  obtain ⟨z, hz, hzuniq⟩ := hpartner p hp
  obtain ⟨t, ht, htuniq⟩ := hpartner q hq
  have hzt : z ≠ t := by
    intro heq
    have hp' : p ∈ label t := by rw [← heq]; exact hz.2.2
    exact hpq (hoverlap t ht.1 ht.2.1 p hp q hq hp' ht.2.2)
  have heq :
      W.filter (fun v => Adj w v ∧ ∃ r ∈ label w, r ∈ label v) = {z, t} := by
    ext v
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hav, r, hr, hrv⟩
      rw [hl] at hr
      rcases mem_insert.mp hr with hr | hr
      · subst r
        exact Or.inl (hzuniq v ⟨hv, hav, hrv⟩)
      · have hr' : r = q := mem_singleton.mp hr
        subst r
        exact Or.inr (htuniq v ⟨hv, hav, hrv⟩)
    · intro hv
      rcases hv with rfl | rfl
      · exact ⟨hz.1, hz.2.1, p, hp, hz.2.2⟩
      · exact ⟨ht.1, ht.2.1, q, hq, ht.2.2⟩
  rw [heq]
  simp [hzt]

/-- Once two internal partners are present in a degree-two set, no partner lies outside. -/
theorem degree_two_component_closed {ι : Type*} [DecidableEq ι]
    (neighbors C : Finset ι)
    (hdegree : neighbors.card = 2) (hinternal : (neighbors ∩ C).card = 2) :
    neighbors ⊆ C := by
  have heq : neighbors ∩ C = neighbors :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  intro v hv
  have hv' : v ∈ neighbors ∩ C := by rw [heq]; exact hv
  exact (mem_inter.mp hv').2

end FloodNewP1Pairs
