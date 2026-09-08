/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Tactic

/-!
Graph-level foundations for the September deductions.
All conclusions below start from Mathlib's actual strongly regular graph
predicate, rather than an assumed terminal contradiction. No searches over
graphs, `native_decide`, added axioms, or admitted proofs are used.
-/

open Finset Matrix

namespace FloodGraphFoundation

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def commons (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

theorem mem_commons {u v w : V} :
    w ∈ commons G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commons]

theorem commons_card (u v : V) :
    (commons G u v).card = Fintype.card (G.commonNeighbors u v) := by
  classical
  rw [← Set.toFinset_card]
  congr 1
  ext w
  simp [commons, SimpleGraph.commonNeighbors]

theorem adjacent_common_unique (h : G.IsSRGWith 99 14 1 2)
    {u v a b : V} (huv : G.Adj u v)
    (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) : a = b := by
  have hc : (commons G u v).card ≤ 1 := by
    rw [commons_card, h.of_adj u v huv]
  exact Finset.card_le_one.mp hc a (by simp [commons, hua, hva])
    b (by simp [commons, hub, hvb])

/-- Every neighborhood induces a matching: adjacent vertices have exactly
one common neighbor, so each neighbor has exactly one partner. -/
theorem local_matching (h : G.IsSRGWith 99 14 1 2) {z p : V}
    (hzp : G.Adj z p) :
    ∃! q, G.Adj z q ∧ G.Adj p q := by
  have hc : (commons G z p).card = 1 := by
    rw [commons_card, h.of_adj z p hzp]
  simpa [commons] using Finset.card_eq_one_iff_existsUnique.mp hc

/-- A label represented by distinct neighbors of one vertex cannot contain
two edges sharing an endpoint. This is the graph-level matching obstruction. -/
theorem no_label_cherry (h : G.IsSRGWith 99 14 1 2)
    {z p q r : V} (hzp : G.Adj z p) (hzq : G.Adj z q)
    (hzr : G.Adj z r) (hpq : G.Adj p q) (hpr : G.Adj p r)
    (hqr : q ≠ r) : False := by
  exact hqr (adjacent_common_unique G h hzp hzq hpq hzr hpr)

/-- The alignment step in the orbit proof. An edge p-q has its common
neighbor in U. Since p has only one neighbor in U, that common neighbor
is z. Thus the prescribed neighbor q of p is also adjacent to z. -/
theorem orbit_edge_alignment (h : G.IsSRGWith 99 14 1 2)
    (U : Finset V) {z p q : V} (hz : z ∈ U)
    (hzp : G.Adj z p) (hpq : G.Adj p q)
    (hcarrier : ∀ w, G.Adj p w → G.Adj q w → w ∈ U)
    (hmatch : ∀ w ∈ U, G.Adj p w → w = z) : G.Adj z q := by
  obtain ⟨w, hw, _⟩ := local_matching G h hpq
  have hwz : w = z := hmatch w (hcarrier w hw.1 hw.2) hw.1
  subst w
  exact hw.2.symm

/-- A vertex outside a triangle cannot meet two vertices of that triangle. -/
theorem triangle_external_at_most_one (h : G.IsSRGWith 99 14 1 2)
    {p q r z : V} (hpq : G.Adj p q) (hpr : G.Adj p r)
    (hqr : G.Adj q r) (hzr : z ≠ r)
    (hzp : G.Adj z p) (hzq : G.Adj z q) : False := by
  exact hzr (adjacent_common_unique G h hpq hzp.symm hzq.symm hpr hqr)

/-- The actual adjacency matrix equation, derived from `IsSRGWith`. -/
theorem adjacency_equation (R : Type*) [CommRing R]
    (h : G.IsSRGWith 99 14 1 2) :
    let A := G.adjMatrix R
    A * A + A = (12 : R) • 1 + (2 : R) • (Matrix.of fun _ _ => 1) := by
  dsimp
  have he := h.matrix_eq (α := R)
  rw [pow_two] at he
  ext u v
  have heuv := congrFun (congrFun he u) v
  simp only [Matrix.add_apply, Matrix.smul_apply] at heuv
  rw [Matrix.add_apply, heuv]
  by_cases huv : u = v
  · subst v
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.one_apply,
      Matrix.smul_apply] <;> norm_num
  · by_cases ha : G.Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.one_apply,
        Matrix.smul_apply, huv, ha] <;> norm_num

/-- A saturated induced subgraph cannot have an external vertex adjacent
to two of its vertices. The hypotheses say all common neighbors of its
distinct vertices already lie inside. -/
theorem saturated_external_unique (S : Finset V)
    (hsat : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∀ z, G.Adj p z → G.Adj q z → z ∈ S)
    {z p q : V} (hz : z ∉ S) (hp : p ∈ S) (hq : q ∈ S)
    (hzp : G.Adj z p) (hzq : G.Adj z q) : p = q := by
  by_contra hne
  exact hz (hsat p hp q hq hne z hzp.symm hzq.symm)

/-- In fibers of a unique-neighbor grid, a triangle has three distinct roots. -/
theorem triangle_roots_distinct (h : G.IsSRGWith 99 14 1 2)
    {a b c root : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) (har : G.Adj a root) (hbr : G.Adj b root)
    (hrc : root ≠ c) : False := by
  exact hrc (adjacent_common_unique G h hab har hbr hac hbc)

end FloodGraphFoundation

#print axioms FloodGraphFoundation.adjacency_equation
#print axioms FloodGraphFoundation.local_matching
#print axioms FloodGraphFoundation.no_label_cherry
#print axioms FloodGraphFoundation.orbit_edge_alignment
