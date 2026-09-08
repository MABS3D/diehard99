/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodInvolution.lean — the ORDER-2 FRAMEWORK, parity layer (Round 9,
flood-spectrum.tex Theorem invol, fixed-point structure), kernel-verified.

For an involutive automorphism σ of a graph:
  * fixed_card_parity — #fixed points ≡ #vertices (mod 2)
    (for srg(99,14,1,2): f is ODD)
  * fixed_nbr_parity — at a fixed vertex, #fixed neighbours ≡ degree
    (mod 2) (degree 14: EVEN fixed neighbours)
  * fixed_common_neighbor — λ = 1: the unique common neighbour of two
    adjacent fixed vertices is itself fixed (the fixed subgraph is
    edge-locally closed)

The spectral bound f ≤ 17 and the p = 2 quotient identity remain queued
(they need eigenvalue-multiplicity machinery).  No sorry, standard
axioms only.
-/

import Mathlib

open Finset

namespace FloodInvolution

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (σ : V ≃ V)
  (hadj : ∀ a b : V, G.Adj (σ a) (σ b) ↔ G.Adj a b)
  (hinv : ∀ v : V, σ (σ v) = v)

include hinv in
/-- Pairing engine: a set closed under a fixed-point-free restriction of
an involution has even cardinality. -/
theorem even_card_of_moved (s : Finset V)
    (hmem : ∀ a ∈ s, σ a ∈ s) (hne : ∀ a ∈ s, σ a ≠ a) :
    2 ∣ s.card := by
  have hsum : ∑ _x ∈ s, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a _
      decide
    · intro a ha _
      exact hne a ha
    · intro a ha
      exact hmem a ha
    · intro a _
      exact hinv a
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (CharP.cast_eq_zero_iff (ZMod 2) 2 s.card).mp hsum

include hinv in
/-- Fixed-point parity: #fixed ≡ #vertices (mod 2).  With 99 vertices,
every involution has an ODD number of fixed points. -/
theorem fixed_card_parity :
    Fintype.card V % 2
      = (Finset.univ.filter (fun v => σ v = v)).card % 2 := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset V)) (p := fun v => σ v = v)
  have hmoved : 2 ∣
      (Finset.univ.filter (fun v => ¬ σ v = v)).card := by
    apply even_card_of_moved σ hinv
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hc
      have h : a = σ a := (hinv a).symm.trans hc
      exact ha.2 h.symm
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact ha.2
  rw [Finset.card_univ] at hsplit
  omega

include hadj hinv in
/-- Neighbour parity at a fixed vertex: #fixed neighbours ≡ degree
(mod 2).  With degree 14, a fixed vertex has an even number of fixed
neighbours. -/
theorem fixed_nbr_parity (v : V) (hv : σ v = v) :
    G.degree v % 2
      = ((G.neighborFinset v).filter (fun w => σ w = w)).card % 2 := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := G.neighborFinset v) (p := fun w => σ w = w)
  have hmoved : 2 ∣
      ((G.neighborFinset v).filter (fun w => ¬ σ w = w)).card := by
    apply even_card_of_moved σ hinv
    · intro a ha
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha ⊢
      refine ⟨?_, ?_⟩
      · have h := (hadj v a).mpr ha.1
        rw [hv] at h
        exact h
      · intro hc
        have h : a = σ a := (hinv a).symm.trans hc
        exact ha.2 h.symm
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact ha.2
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
  omega

include hadj in
/-- λ = 1 closure: the unique common neighbour of two adjacent fixed
vertices is itself fixed. -/
theorem fixed_common_neighbor (u v w : V) (hu : σ u = u) (hv : σ v = v)
    (huw : G.Adj u w) (hvw : G.Adj v w)
    (huniq : ∀ x : V, G.Adj u x → G.Adj v x → x = w) :
    σ w = w := by
  apply huniq
  · have h := (hadj u w).mpr huw
    rw [hu] at h
    exact h
  · have h := (hadj v w).mpr hvw
    rw [hv] at h
    exact h

end FloodInvolution
