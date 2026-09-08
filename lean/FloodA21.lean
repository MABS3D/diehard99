/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodA21.lean — Round 10e support (f = 1 involution campaign):
the sign algebra of apex non-adjacency, the product-regrouping engine
behind the two-sided sign evaluations, and the counting arithmetic of
the a = 21 collapse.  Kernel-verified; no sorry; standard axioms only.

The terminal step of Round 10e — the Kneser graph K(7,2) admits no
triangle decomposition (0 exact covers among its 105 three-matchings,
triangle span = full 85-dimensional cycle space) — is a finite search
cross-checked in exact arithmetic twice with an STS(2,3,7) = 30
positive control (f1_a21_kneser.py, f1_a21_selftest.py); it is beyond
kernel decide at this size and carries tag [V]-computational.
-/

import Mathlib

open Finset

namespace FloodA21

/-- Two triangles sharing an edge multiply to the sign of the 4-cycle
they bound: the shared edge squares away. -/
theorem shared_edge_product (a b c d e : ℤ) (ha : a = 1 ∨ a = -1) :
    (a*b*c) * (a*d*e) = b*c*d*e := by
  rcases ha with h | h <;> subst h <;> ring

/-- Sign core of apex non-adjacency: over an unbalanced 4-cycle
(bcde = −1), the two triangles over a shared apex edge have opposite
signs. -/
theorem apex_nonadj_core (a b c d e : ℤ)
    (ha : a = 1 ∨ a = -1) (hcyc : b*c*d*e = -1) :
    (a*b*c) * (a*d*e) = -1 := by
  rw [shared_edge_product a b c d e ha, hcyc]

/-- Hence they cannot both be negative — with the covering law
(no positive triangle through an edge of a matching triangle) this
forces the two apexes of a matched pair to be non-adjacent. -/
theorem apex_no_both_negative (a b c d e : ℤ)
    (ha : a = 1 ∨ a = -1) (hcyc : b*c*d*e = -1)
    (h1 : a*b*c = -1) (h2 : a*d*e = -1) : False := by
  have h := apex_nonadj_core a b c d e ha hcyc
  rw [h1, h2] at h
  norm_num at h

/-- The regrouping engine: for any finite family of edge sets, the
product of the per-set sign products equals the product over edges of
ε raised to the number of sets through the edge.  (This is the identity
behind both sides of the unbalanced-fibre evaluation and the parity
mechanism of Round 10d.) -/
theorem prod_regroup {E : Type*} [Fintype E] [DecidableEq E]
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (side : ι → Finset E)
    (ε : E → ℤ) :
    ∏ t ∈ T, ∏ e ∈ side t, ε e
      = ∏ e : E, ε e ^ (T.filter (fun t => e ∈ side t)).card := by
  calc ∏ t ∈ T, ∏ e ∈ side t, ε e
      = ∏ t ∈ T, ∏ e : E, (if e ∈ side t then ε e else 1) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ e : E, ∏ t ∈ T, (if e ∈ side t then ε e else 1) :=
        Finset.prod_comm
    _ = ∏ e : E, ε e ^ (T.filter (fun t => e ∈ side t)).card := by
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [← Finset.prod_filter, Finset.prod_const]

/-- Any triangle decomposition of K(7,2) has exactly five triples
missing each K₇-vertex: 45 pairs avoid v, each of the d triples missing
v covers 3 of them, each of the 35 − d others covers exactly 1. -/
theorem five_per_vertex (d : ℤ) (h : 45 = 3*d + (35 - d)) : d = 5 := by
  omega

/-- a = 21 collapse arithmetic: interior degree of a matched-fibre
vertex (disjoint type-a fibres in K₇), the forced interior edge count,
and forced alignment of all 105 disjoint triples. -/
theorem a21_degree : (21 : ℤ) + 1 - 6 - 6 = 10 := by norm_num

theorem a21_edges : (105 : ℤ) * 2 = 210 := by norm_num

theorem a21_alignment (al : ℕ) (h2 : 2 * al = 210) : al = 105 := by
  omega

end FloodA21

#print axioms FloodA21.apex_no_both_negative
#print axioms FloodA21.prod_regroup
#print axioms FloodA21.five_per_vertex
