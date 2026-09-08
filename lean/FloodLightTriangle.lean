/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodLightTriangle.lean — LAW T (light-triangle law) of the order-2
framework (involution campaign), kernel-verified.

Setting: σ is an automorphism of a graph G satisfying the LOCAL
srg(99,14,1,2) axioms (λ = 1, μ = 2 — taken as hypotheses; the global
srg supplies them).  A vertex is *fixed* if σ x = x; d_F counts fixed
neighbours.

LAW T.  If u is fixed with fixed neighbours exactly {v, w} and v ~ w
(the light triangle — the edge v ~ w is forced upstream by edge-local
closure, FloodInvolution.fixed_common_neighbor), then w has NO fixed
neighbour outside {u, v}; symmetrically for v.  Hence d_F(v) = d_F(w)
= 2 and {u, v, w} is an isolated K₃ component of the fixed subgraph.

The pincer (`lightK3_pincer`): a fixed neighbour x of w with
x ∉ {u, v} would satisfy
  (1) u ≁ x    — x is fixed, so adjacency to u would put x in {v, w};
  (2) v ~ x    — μ = 2: the two common neighbours of u, x form a
                 σ-invariant 2-set containing the fixed vertex w,
                 hence pointwise fixed (`two_set_fixed`); the second
                 common neighbour is a fixed neighbour of u other
                 than w, so it is v;
  (3) λ-clash  — u and x are two distinct common neighbours of the
                 adjacent pair v ~ w, contradicting λ = 1.

NOTE (hypothesis audit): σ² = id is never needed.  The pincer uses
only that σ is an adjacency-preserving bijection — injectivity powers
`two_set_fixed`.  The involution enters the campaign upstream (parity
forces d_F(u) even; edge-local closure forces the triangle), not here;
the theorems below therefore hold for any automorphism σ.

No sorry, no native_decide; standard axioms only (#print axioms at the
end of the file).
-/

import Mathlib

open Finset

namespace FloodLightTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (σ : V ≃ V)
  (hadj : ∀ a b : V, G.Adj (σ a) (σ b) ↔ G.Adj a b)

/-- The common-neighbour finset of two vertices. -/
def commons (a b : V) : Finset V :=
  G.neighborFinset a ∩ G.neighborFinset b

lemma mem_commons {a b y : V} :
    y ∈ commons G a b ↔ G.Adj a y ∧ G.Adj b y := by
  simp [commons]

omit [Fintype V] in
/-- KEY LEMMA (pure finset combinatorics): an injective self-map that
stabilizes a 2-element set and fixes one of its elements fixes the
other as well.  For an involution this is the orbit argument; only
injectivity is actually needed. -/
theorem two_set_fixed (s : Finset V) (hcard : s.card = 2)
    (hmem : ∀ y ∈ s, σ y ∈ s) (w : V) (hw : w ∈ s) (hwfix : σ w = w) :
    ∀ y ∈ s, σ y = y := by
  intro y hy
  by_cases hyw : y = w
  · rw [hyw]; exact hwfix
  · -- s has card 2 and contains the distinct elements w, y, so s = {w, y}
    have hsub : ({w, y} : Finset V) ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨hw, Finset.singleton_subset_iff.mpr hy⟩
    have hpair : ({w, y} : Finset V).card = 2 :=
      Finset.card_pair fun h => hyw h.symm
    have heq : ({w, y} : Finset V) = s :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard.trans hpair.symm))
    -- σ y lands in {w, y}; the slot w is taken by the fixed point
    have hσy : σ y ∈ ({w, y} : Finset V) := by
      rw [heq]; exact hmem y hy
    rcases Finset.mem_insert.mp hσy with h | h
    · exact absurd (σ.injective (h.trans hwfix.symm)) hyw
    · exact Finset.mem_singleton.mp h

include hadj in
/-- The common-neighbour set of two fixed vertices is σ-invariant. -/
theorem commons_invariant {a b : V} (ha : σ a = a) (hb : σ b = b) :
    ∀ y ∈ commons G a b, σ y ∈ commons G a b := by
  intro y hy
  rw [mem_commons] at hy ⊢
  refine ⟨?_, ?_⟩
  · have h := (hadj a y).mpr hy.1
    rwa [ha] at h
  · have h := (hadj b y).mpr hy.2
    rwa [hb] at h

include hadj in
/-- **The pincer.**  Light triangle {u, v, w} (u fixed, fixed
neighbours exactly {v, w}); a fixed neighbour x of w outside {u, v}
is impossible.  The local srg data enters as hypotheses: μ = 2 for
the pair u, x conditional on non-adjacency (step 1 derives u ≁ x
inside the proof), and λ = 1 for the adjacent pair v, w.  The
configuration hypotheses σ v = v and v ~ w are recorded (underscored)
for faithfulness to the light-triangle setup but are not consumed:
the pincer needs neither. -/
theorem lightK3_pincer (u v w x : V)
    (hu : σ u = u) (_hv : σ v = v) (hw : σ w = w) (hx : σ x = x)
    (huv : G.Adj u v) (huw : G.Adj u w) (_hvw : G.Adj v w)
    (hwx : G.Adj w x) (hxu : x ≠ u) (hxv : x ≠ v)
    (hufix : ∀ y : V, G.Adj u y → σ y = y → y = v ∨ y = w)
    (hmu : ¬ G.Adj u x → (commons G u x).card = 2)
    (hlam : (commons G v w).card = 1) :
    False := by
  -- x is a neighbour of w, hence x ≠ w
  have hxw : x ≠ w := hwx.ne'
  -- Step 1: u ≁ x — a fixed neighbour of u would lie in {v, w}
  have hux : ¬ G.Adj u x := fun h => by
    rcases hufix x h hx with h' | h'
    · exact hxv h'
    · exact hxw h'
  -- Step 2: μ = 2 pins the second common neighbour of u, x to v
  have hcard2 : (commons G u x).card = 2 := hmu hux
  have hwmem : w ∈ commons G u x := (mem_commons G).mpr ⟨huw, hwx.symm⟩
  have hallfix : ∀ y ∈ commons G u x, σ y = y :=
    two_set_fixed σ (commons G u x) hcard2
      (commons_invariant G σ hadj hu hx) w hwmem hw
  obtain ⟨z, hzmem, hzw⟩ :=
    Finset.exists_mem_ne (s := commons G u x) (by omega) w
  have hz := (mem_commons G).mp hzmem
  have hzv : z = v := by
    rcases hufix z hz.1 (hallfix z hzmem) with h | h
    · exact h
    · exact absurd h hzw
  have hvx : G.Adj v x := by
    rw [← hzv]; exact hz.2.symm
  -- Step 3: λ-clash — u ≠ x are both common to the adjacent pair v ~ w
  have humem : u ∈ commons G v w := (mem_commons G).mpr ⟨huv.symm, huw.symm⟩
  have hxmem : x ∈ commons G v w := (mem_commons G).mpr ⟨hvx, hwx⟩
  have h2 : 2 ≤ (commons G v w).card := by
    have hsub : ({x, u} : Finset V) ⊆ commons G v w :=
      Finset.insert_subset_iff.mpr
        ⟨hxmem, Finset.singleton_subset_iff.mpr humem⟩
    calc (2 : ℕ) = ({x, u} : Finset V).card := (Finset.card_pair hxu).symm
      _ ≤ (commons G v w).card := Finset.card_le_card hsub
  omega

include hadj in
/-- **Law T (light-triangle law), positive form.**  In a graph with
the local srg axioms λ = 1 and μ = 2, if u is fixed with fixed
neighbours exactly {v, w} and v ~ w, then every fixed neighbour of w
lies in {u, v} — so d_F(w) = 2 and the triangle cannot grow. -/
theorem lightTriangle_law
    (hlam : ∀ a b : V, G.Adj a b → (commons G a b).card = 1)
    (hmu : ∀ a b : V, a ≠ b → ¬ G.Adj a b → (commons G a b).card = 2)
    (u v w : V) (hu : σ u = u) (hv : σ v = v) (hw : σ w = w)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hufix : ∀ y : V, G.Adj u y → σ y = y → y = v ∨ y = w) :
    ∀ x : V, G.Adj w x → σ x = x → x = u ∨ x = v := by
  intro x hwx hx
  by_cases hxu : x = u
  · exact Or.inl hxu
  · by_cases hxv : x = v
    · exact Or.inr hxv
    · exact (lightK3_pincer G σ hadj u v w x hu hv hw hx huv huw hvw hwx
        hxu hxv hufix (fun hnadj => hmu u x (Ne.symm hxu) hnadj)
        (hlam v w hvw)).elim

include hadj in
/-- Law T for the third corner: symmetrically, every fixed neighbour
of v lies in {u, w} — an instance of `lightTriangle_law` with v and w
exchanged.  Together: d_F(v) = d_F(w) = 2 and {u, v, w} is an isolated
K₃ component of the fixed subgraph. -/
theorem lightTriangle_law_symm
    (hlam : ∀ a b : V, G.Adj a b → (commons G a b).card = 1)
    (hmu : ∀ a b : V, a ≠ b → ¬ G.Adj a b → (commons G a b).card = 2)
    (u v w : V) (hu : σ u = u) (hv : σ v = v) (hw : σ w = w)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hufix : ∀ y : V, G.Adj u y → σ y = y → y = v ∨ y = w) :
    ∀ x : V, G.Adj v x → σ x = x → x = u ∨ x = w :=
  lightTriangle_law G σ hadj hlam hmu u w v hu hw hv huw huv hvw.symm
    (fun y hy hfy => (hufix y hy hfy).symm)

/-- Arithmetic corollary: light vertices partitioned into disjoint
triangles (T of them) ⟹ 3 ∣ L. -/
theorem lights_mod3 (L T : ℕ) (h : L = 3 * T) : 3 ∣ L := ⟨T, h⟩

end FloodLightTriangle

#print axioms FloodLightTriangle.mem_commons
#print axioms FloodLightTriangle.two_set_fixed
#print axioms FloodLightTriangle.commons_invariant
#print axioms FloodLightTriangle.lightK3_pincer
#print axioms FloodLightTriangle.lightTriangle_law
#print axioms FloodLightTriangle.lightTriangle_law_symm
#print axioms FloodLightTriangle.lights_mod3
