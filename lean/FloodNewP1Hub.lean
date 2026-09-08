/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
Construction of the hub permutation from unique outgoing and incoming phase
neighbors. The local SRG argument establishing those uniqueness hypotheses
is a separate bridge. This file proves that they really yield a permutation,
and that the three actual phases give R + P + transpose(P).
-/

namespace FloodNewP1Hub

open Finset

theorem permutation_from_two_matchings {H : Type*}
    (plus minus : H → H → Prop)
    (hdual : ∀ v w, plus v w ↔ minus w v)
    (hout : ∀ v, ∃! w, plus v w)
    (hin : ∀ v, ∃! w, minus v w) :
    ∃ P : H ≃ H, ∀ v w, plus v w ↔ P v = w := by
  classical
  let f : H → H := fun v => Classical.choose (hout v)
  have hf : ∀ v, plus v (f v) := fun v => (Classical.choose_spec (hout v)).1
  have hu : ∀ v w, plus v w → w = f v :=
    fun v => (Classical.choose_spec (hout v)).2
  have hinj : Function.Injective f := by
    intro v w heq
    obtain ⟨z, hz, hzuniq⟩ := hin (f v)
    have hv : minus (f v) v := (hdual v (f v)).mp (hf v)
    have hw : minus (f v) w := by
      rw [heq]
      exact (hdual w (f w)).mp (hf w)
    exact (hzuniq v hv).trans (hzuniq w hw).symm
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨v, hv, _⟩ := hin w
    exact ⟨v, (hu v w ((hdual v w).mpr hv)).symm⟩
  let P : H ≃ H := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨P, ?_⟩
  intro v w
  constructor
  · intro h
    exact (hu v w h).symm
  · intro h
    have heq : f v = w := h
    rw [← heq]
    exact hf v

private theorem two_ne_zero : (2 : ZMod 3) ≠ 0 := by
  change ¬ ((2 : ℕ) : ZMod 3) = 0
  rw [ZMod.natCast_eq_zero_iff]
  omega

theorem phase_univ : (univ : Finset (ZMod 3)) = {0, 1, -1} := by
  have h1n : (1 : ZMod 3) ≠ -1 := by
    intro h
    apply two_ne_zero
    linear_combination h
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, ZMod.card]
  simp [h1n]

def phaseDegree {H : Type*} (Adj : (H × ZMod 3) → (H × ZMod 3) → Prop)
    [DecidableRel Adj] (v w : H) : ℤ :=
  ∑ δ : ZMod 3, if Adj (v, 0) (w, δ) then 1 else 0

/--
Translation-invariant symmetric adjacency, together with one neighbor in each
nonzero phase, gives the exact P1 hub formula and a derangement P.
-/
theorem hub_phase_decomposition {H : Type*} [DecidableEq H]
    (Adj : (H × ZMod 3) → (H × ZMod 3) → Prop) [DecidableRel Adj]
    (hsym : ∀ u v, Adj u v → Adj v u)
    (hshift : ∀ v w i j k,
      Adj (v, i + k) (w, j + k) ↔ Adj (v, i) (w, j))
    (hplus : ∀ v, ∃! w, Adj (v, 0) (w, 1))
    (hminus : ∀ v, ∃! w, Adj (v, 0) (w, -1))
    (hind : ∀ v, ¬ Adj (v, 0) (v, 1)) :
    ∃ P : H ≃ H,
      (∀ v, P v ≠ v) ∧
      (∀ v w, phaseDegree Adj v w =
        (if Adj (v, 0) (w, 0) then 1 else 0) +
        (if P v = w then 1 else 0) +
        (if P w = v then 1 else 0)) := by
  classical
  let plus : H → H → Prop := fun v w => Adj (v, 0) (w, 1)
  let minus : H → H → Prop := fun v w => Adj (v, 0) (w, -1)
  have hdual : ∀ v w, plus v w ↔ minus w v := by
    intro v w
    have hshift' : Adj (w, 1) (v, 0) ↔ Adj (w, 0) (v, -1) := by
      simpa using hshift w v 0 (-1) 1
    exact ⟨fun h => hshift'.mp (hsym _ _ h), fun h => hsym _ _ (hshift'.mpr h)⟩
  obtain ⟨P, hP⟩ := permutation_from_two_matchings plus minus hdual hplus hminus
  refine ⟨P, ?_, ?_⟩
  · intro v hv
    exact hind v ((hP v v).mpr hv)
  · intro v w
    have hm : Adj (v, 0) (w, -1) ↔ P w = v := (hdual w v).symm.trans (hP w v)
    have hp : Adj (v, 0) (w, 1) ↔ P v = w := hP v w
    have h1n : (1 : ZMod 3) ≠ -1 := by
      intro h
      apply two_ne_zero
      linear_combination h
    unfold phaseDegree
    rw [phase_univ]
    rw [sum_insert (by simp), sum_insert (by simpa using h1n), sum_singleton]
    simp only [hp, hm]
    ring

end FloodNewP1Hub
