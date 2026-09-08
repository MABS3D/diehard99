# Three skeleton exclusions from the label matching theorem

Date: 2026-09-08. Method: exact counting and the label matching theorem. No enumerator, solver, skeleton scan, mathematical program, numerical calculation, or Lean decision procedure was used.

**Result.** The following t=6 skeletons are impossible for an actual order-three lift:

- C5 together with an isolated vertex;
- K2,3 together with an isolated vertex;
- a component C4, with the remaining two vertices either isolated or joined by an edge.

The proof gives necessary inequalities directly from the skeleton. It does not inspect or rely on a census of skeletons, and it does not close t=6 in general.

## 1. Hypotheses and common notation

Let N be the six-vertex triangle-orbit skeleton. There are 27 nontriangle block labels eᵤ⊆V(N), with binary incidence matrix M satisfying

\[
MM^{\mathsf T}=6J+6I-5N-N^2.
\]

Write dₚ for the degree of p and cₚq for the number of common neighbours of p,q in N. Then the number of labels containing p is

\[
r_p=12-d_p,
\]

and, for p≠q, the number containing both is

\[
\lambda_{pq}=6-5N_{pq}-c_{pq}.\tag{1}
\]

The label matching theorem, proved directly from λ=1 in the original graph in `docs/LOGIC-T6-P3-CONTINUATION-2026-09-08.md`, says

\[
\Delta(N[e_u])\le1\quad\text{for every block }u.\tag{2}
\]

In particular, no label contains three points spanning a path with two edges. Also every skeleton edge lies in at most one skeleton triangle, because its coverage 1−cₚq in (1) is nonnegative.

The statements below use (2), so their scope is actual lifts to the original graph. They are not assertions that the real moment equations alone have no relaxed solution.

## 2. A conditional capacity at an isolated point

Suppose z is an isolated vertex of N. It belongs to twelve labels, and each of the other five points occurs together with z in exactly six labels. Therefore

\[
\sum_{u:z\in e_u}|e_u\setminus\{z\}|=30.\tag{3}
\]

If every label containing z has at most three other points, and at most b of these twelve labels can have three other points, then

\[
30\le2\cdot12+b.
\]

Thus necessarily b≥6. This conditional capacity will contradict two different skeleton geometries.

### C5 plus an isolated vertex

On a five-cycle, any four vertices contain a two-edge path. A three-vertex subset satisfying (2) has exactly one edge: it cannot have two edges by (2), and it cannot be independent because C5 has independence number 2. Thus a label containing z has at most three cycle points, and every label with three contains exactly one cycle edge.

Every edge of C5 has no common skeleton neighbour, hence appears in exactly one label by (1). Different three-point cycle subsets in labels containing z consequently consume different cycle edges. There are only five edges, so b≤5. Equation (3) would give

\[
30\le24+5=29,
\]

a contradiction. **N=C5⊔K1 is impossible.**

### K2,3 plus an isolated vertex

Let A,B be the parts of sizes 2 and 3. A subset meeting both parts and having at least three points contains a two-edge path. Therefore the only three-point subset of K2,3 allowed by (2) is B itself, and no allowed subset has more than three points.

Each pair of vertices in B has two common skeleton neighbours, so its label coverage is 6−2=4. A label containing all of B uses that pair coverage. Thus there are at most four labels containing z and all three vertices of B, giving b≤4. Equation (3) would now give

\[
30\le24+4=28,
\]

a contradiction. **N=K2,3⊔K1 is impossible.**

## 3. The four-cycle incidence inequality

Let W be the vertex set of a four-cycle in N. A diagonal of this cycle cannot be an N-edge: it would have the other two cycle vertices as common neighbours and would violate the nonnegative edge coverage 1−cₚq. Thus the four-cycle is induced.

Every three points of W span a two-edge path. Hence (2) gives

\[
k_u:=|e_u\cap W|\in\{0,1,2\}.
\]

For these three possible integers,

\[
[k_u>0]=k_u-\binom{k_u}{2}.
\]

Summing over the 27 labels yields the exact union formula and inequality

\[
\#\{u:e_u\cap W\ne\varnothing\}
=\sum_{p\in W}(12-d_p)
-\sum_{\{p,q\}\subset W}(6-5N_{pq}-c_{pq})
\le27.\tag{4}
\]

This is a necessary inequality expressed entirely in N.

If W is a connected component, each of its four points has degree 2. The four adjacent pairs have coverage 1, and the two opposite pairs have coverage 4. Formula (4) gives

\[
\#\{u:e_u\cap W\ne\varnothing\}
=4\cdot10-(4\cdot1+2\cdot4)=28,
\]

contradicting the existence of only 27 labels. **A component C4 is impossible**, regardless of whether the remaining two vertices are adjacent to each other.

For completeness, there is also a convenient form of (4) when W is not a component. For each of the two outside vertices v put aᵥ=|N(v)∩W|. Then

\[
\#\{u:e_u\cap W\ne\varnothing\}
=28+\sum_{v\notin W}\left(\binom{a_v}{2}-a_v\right).
\tag{5}
\]

Indeed Σp∈W dₚ=8+Σaᵥ, while

\[
\sum_{\{p,q\}\subset W}c_{pq}
=\sum_{v\in V(N)}\binom{|N(v)\cap W|}{2}
=4+\sum_{v\notin W}\binom{a_v}{2}.
\]

An outside vertex cannot have three or four neighbours on the four-cycle: among three such neighbours one is adjacent on the cycle to two others, and its edge to the outside vertex would then have two common neighbours. Thus aᵥ∈{0,1,2}. Equation (5) in particular requires at least one of the outside vertices to meet W, recovering the component exclusion without any listing of attachments.

## 4. Two general skeleton consequences

These observations are useful necessary conditions, not additional complete exclusions beyond Sections 2–3.

### A triangle dominates the other three skeleton vertices

Let T be a triangle of N. Every edge of T already has one common neighbour within T, so (1) says its pair coverage is zero. Thus a label contains at most one point of T, and

\[
\sum_{p\in T}(12-d_p)\le27.
\]

Equivalently Σp∈T dₚ≥9. The three internal edges contribute 6 to this degree sum, so there are at least three edges from T to its three-vertex complement. An outside vertex can meet at most one point of T, since meeting two would give the edge between those two triangle points a second common neighbour. Therefore there are exactly three crossing edges, one from each outside vertex.

Consequently every outside vertex has exactly one neighbour in T, Σp∈T dₚ=9, and every block label contains exactly one point of T. In particular a skeleton with an isolated vertex must be triangle-free. This consequence already follows from the coverage equation, without (2).

### An edge bounds the size of its unique label

If pq is a skeleton edge with no common skeleton neighbour, (1) gives a unique label e containing p,q. By (2), every further point in e is adjacent to neither p nor q. Their neighbour sets are disjoint, and contain q and p respectively. Hence

\[
|e|\le2+6-d_p-d_q=8-d_p-d_q.\tag{6}
\]

In particular, if dₚ+dq=6 then its unique label is exactly {p,q}; if the sum is 5 the label has size at most 3. No matching or label census is needed for these bounds.

## 5. Scope and review

The concrete exclusions are C5⊔K1, K2,3⊔K1, and a component C4. They were independently checked by another agent against the incidence counts, including the capacities 30 versus 29, 30 versus 28, and the union count 28 versus 27.

No exhaustive list of all possible skeletons is asserted. The empty skeleton, other sparse skeletons, and other remaining t=6 families are not excluded by this note. The arguments are mathematical proofs, not formal kernel verification or claims of external publication novelty.
