/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodPrism.lean — the PRISM ARGUMENT of the flood (flood-spectrum.tex,
Lemma rigid final clause + Theorem exec (iii), equality profiles C3/C4).

Setting: in the (6,6,6,3,3,3) equality profiles, the two cap-pinned
6-cycles force orthogonal (2,2,2) class matchings on the six points whose
union is a point-6-cycle; those six point pairs have their pair capacity 6
fully consumed (overlap6 of FloodNo3Rigidity.lean).  The third 6-cycle is
forced into six size-3 blocks (rigid_all_threes_6 of
FloodSecondMoment.lean), and each such block's three point pairs must avoid
the consumed 6-cycle pairs — i.e. every block is a TRIANGLE of the
complement of the point-6-cycle.

This file proves the graph-theoretic core, quantified over EVERY relabeling
of the 6-cycle (so no "WLOG" is needed downstream), by kernel decide:

  prism_structure : for every injective f : Fin 6 → Fin 6, the complement
  of the 6-cycle f(0)f(1)…f(5)f(0) — a triangular prism — has EXACTLY 2
  triangles, and exactly 3 of its 9 edges (the "vertical" ones) lie in no
  triangle.

Downstream (paper step): six size-3 blocks need six triangles from a
2-triangle supply only if repetition were free — but every repeated
triangle stacks pair coverage on its three pairs (capacity 6 each) while
the three vertical edges of the prism receive coverage only from the two
triangles' pairs — never.  Their pair capacity 6 must then be met entirely
by the remaining cycles, whose μ-caps cannot supply it (budget arithmetic
in FloodSecondMoment.lean).  Verified exactly in t6_hand_kills.py.

No axioms, no native_decide, no sorry: plain kernel decide over the 6⁶
maps (720 injective).
-/

import Mathlib

namespace FloodPrism

/-- The six edges of the relabeled 6-cycle f(0)f(1)…f(5)f(0). -/
def cEdges (f : Fin 6 → Fin 6) : List (Fin 6 × Fin 6) :=
  [(f 0, f 1), (f 1, f 2), (f 2, f 3), (f 3, f 4), (f 4, f 5), (f 5, f 0)]

/-- Adjacency in the relabeled 6-cycle. -/
def adjC (f : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  (cEdges f).contains (i, j) || (cEdges f).contains (j, i)

/-- Adjacency in the complement (the prism, when f is injective). -/
def adjP (f : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  (i != j) && !(adjC f i j)

/-- Triangle test in the complement. -/
def isTri (f : Fin 6 → Fin 6) (i j k : Fin 6) : Bool :=
  adjP f i j && adjP f i k && adjP f j k

/-- Number of triangles of the complement (ordered triples i < j < k). -/
def triCount (f : Fin 6 → Fin 6) : ℕ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
    if (i < j ∧ j < k) ∧ isTri f i j k = true then 1 else 0

/-- Edge (i,j) of the complement lies in some triangle. -/
def coveredEdge (f : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  decide (∃ k : Fin 6, isTri f i j k = true)

/-- Number of complement edges lying in NO triangle (the vertical edges). -/
def nakedCount (f : Fin 6 → Fin 6) : ℕ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if i < j ∧ adjP f i j = true ∧ coveredEdge f i j = false then 1 else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- THE PRISM THEOREM.  The complement of EVERY 6-cycle on six labeled
points has exactly two triangles, and exactly three of its edges lie in no
triangle.  (Injectivity is stated elementwise to keep the decide
self-contained.) -/
theorem prism_structure :
    ∀ f : Fin 6 → Fin 6, (∀ a b : Fin 6, f a = f b → a = b) →
      triCount f = 2 ∧ nakedCount f = 3 := by
  decide +kernel

end FloodPrism
