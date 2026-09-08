# Local restrictions on the `r = 3` flag geometry

Date: 2026-09-08.

This continues [LOGIC-T6-K33-R3-FLAGS-2026-09-08.md](LOGIC-T6-K33-R3-FLAGS-2026-09-08.md). We retain its affine coordinates, the actual vertex classes `U,V,X`, and the given automorphism

\[
\sigma:(x,y)\longmapsto(x,y+1).
\]

The results below are additional local restrictions. In particular, they exclude the endpoint `e(U,U)=57` whenever any one of the three groups of `U` vertices defined below contains a triangle of free edges. They do **not** exclude the whole endpoint or the `r=3` sector. No enumerator, solver, phase scan, or mathematical program was used.

## 1. The `U` labels in a neighborhood form a small forest

Let `A,B,C` be the three vertical classes of core points. Write `U_C` for the nine `U` vertices whose two core neighbors lie in `A` and `B`. Thus

\[
U=U_A\sqcup U_B\sqcup U_C.
\]

Fix `u` in `U_C`, with core label `{a,b}`, where `a` belongs to `A` and `b` to `B`. Form a graph `L_u` on the nine core points: its edges are the two-point labels of the `U` neighbors of `u`. There are no repeated edges because distinct `U` vertices have distinct core labels.

For each point in `A union B`, exactly one common neighbor with `u` must lie outside the core. At `a` and `b` this is the edge parameter `lambda=1`, with no core contribution. At any other point of `A union B`, the nonedge parameter is `mu=2`, and exactly one common core neighbor is already supplied by `a` or `b`.

For each point of `C`, the common-neighbor count is two, with no core contribution. Noncore common neighbors with a core point are precisely the appropriate `U` and `X` neighbors of `u`. Consequently

\[
\deg_{L_u}(p)\le1\quad(p\in A\cup B),
\qquad
\deg_{L_u}(p)\le2\quad(p\in C).                         \tag{1}
\]

Every label edge joins different vertical classes. In particular there is no edge joining two points of `C`. Every component of `L_u` is therefore an isolated vertex, an edge, or a path of length two; the center of such a path lies in `C`.

Let

\[
d=d_U(u),\qquad j=d_{U_C}(u).
\]

An edge of `L_u` contributes two incidences to `A union B` exactly when its vertex label belongs to `U_C`, and one otherwise. Summing (1) over these six points gives

\[
\boxed{d_U(u)+d_{U_C}(u)\le6.}                         \tag{2}
\]

Two useful special cases are immediate. If `d_U(u)=6`, then `L_u` consists of three disjoint paths of length two, covering all nine points, and `u` has no `U_C` neighbors. If `d_U(u)=5`, then `L_u` contains at least one path of length two and `u` has at most one `U_C` neighbor.

## 2. The induced graph on each `U_C` has maximum degree two

In fact the apparently possible equality `d_{U_C}(u)=3` is impossible.

If it held, (2), together with `d_U(u)>=d_{U_C}(u)`, would imply `d_U(u)=3`. All three label edges would join `A` to `B`. Equality in the six degree capacities would make them a perfect matching between these two three-point classes.

Use the second coordinate to identify both classes with `F_3`. Such a perfect matching has the form

\[
y_B=s y_A+c,\qquad s\in\{1,-1\}.                     \tag{3}
\]

This uses only the following elementary fact: a permutation of `F_3` is determined by its values at zero and one, and its remaining value is forced, so every such permutation is affine.

The given automorphism translates both coordinates by one. Hence its orbits on `U_C` are exactly the sets with `y_B-y_A` constant.

If `s=1` in (3), all three neighbors belong to the same automorphism orbit. A vertex cannot be adjacent to all three vertices of a nontriangular orbit: if the orbit is different from its own, the vertex and its translate would have at least three common neighbors, contrary to `mu=2`; if it is its own orbit, independence already forbids this.

If `s=-1`, the difference `y_B-y_A=y_A+c` takes all three values. One of the proposed neighbors therefore belongs to the orbit of `u`, again contrary to the independence of every noncore orbit.

Thus

\[
\boxed{\Delta(\Gamma[U_C])\le2.}                     \tag{4}
\]

The argument uses the actual order-three action. It does not impose any additional affine symmetry on a completion.

## 3. Free edges inside a group lie in three fixed triangles

Call a `U` edge **free** if its two core labels are disjoint. The earlier flag note proved that every `U` vertex has exactly two nonfree `U` neighbors, one at each of its core point neighbors. Those edges total 27; writing `a=e(U,U)`, the number of free `U` edges is `f=a-27`.

Represent a vertex in `U_C` by its label coordinates `(y_A,y_B)`. If two such labels are disjoint, both coordinate differences are nonzero. There are two possibilities over `F_3`:

* The coordinate differences are equal. The vertices then belong to the same orbit of `sigma`, so they cannot be adjacent.
* The coordinate differences are opposite. Their coordinate sums are equal.

It follows that every free edge internal to `U_C` is contained in one of the three triples

\[
\mathcal T_s=\{(y_A,y_B):y_A+y_B=s\},
\qquad s\in\mathbb F_3.                              \tag{5}
\]

Each triple has three vertices with pairwise disjoint labels. These are three possible triangles, not asserted edges of the unknown graph. The automorphism cyclically permutes the triples, because it changes their sums by two.

Consequently the free graph internal to `U_C` is three isomorphic subgraphs of a triangle. In particular it has at most nine edges. If it contains no full triangle, it has at most six edges. This is a structural inclusion, with no scan of graphs or gain assignments.

## 4. A full free triangle makes an entire group rigid inside `U`

Suppose one of the triples in (5) is a triangle of free edges in the completion. Its translates are also triangles, so all three triples are triangles.

Every vertex `u` in `U_C` then has two free neighbors inside `U_C` and its two nonfree `U` neighbors. Thus `d_U(u)>=4` and `d_{U_C}(u)>=2`. Equation (2) forces

\[
\boxed{d_U(u)=4,\qquad d_{U_C}(u)=2
       \quad\hbox{for every }u\in U_C.}             \tag{6}
\]

The two nonfree neighbors are outside `U_C`. There are no other free neighbors. Hence a full free triangle has the following consequences for its whole nine-vertex group:

* Its induced graph is exactly three disjoint triangles.
* Its nine free edges are all its incident free `U` edges.
* Each vertex has exactly its two prescribed nonfree `U` neighbors outside the group.

One can also read off the core transition matchings. At every point in `A`, the three labels joining it to `B` must be paired with the three labels joining it to `C`; none can be paired within the first set. The same holds at every point in `B`. This follows from the neighborhood matching at that core point and (6).

## 5. One full free triangle excludes the upper endpoint

Suppose `U_C` contains a full free triangle. Section 4 says that no free edge joins it to another group.

Consider `u` in `U_A`. Its core label has one point in `B` and one point `c` in `C`. Every remaining free `U` neighbor of `u` belongs to `U_A union U_B`. Both these types of label contain a point of `C`. Because the edge is free, that point is different from `c`.

There are only two other points of `C`. At either such point, the residual common-neighbor count with `u` is one: the point is nonadjacent to `u`, and the core neighbor `c` already supplies one of their two common neighbors. Thus at most one free `U` neighbor can use each of these two points. This proves that `u` has at most two free `U` neighbors, and hence `d_U(u)<=4`.

The same proof holds for every vertex of `U_B`. On `U_C`, equation (6) already gives degree four. Therefore

\[
2a=\sum_{u\in U}d_U(u)\le27\cdot4=108.
\]

We have proved the stronger conditional bound

\[
\boxed{\text{A full free triangle internal to any }U_C
       \quad\Longrightarrow\quad a\le54.}           \tag{7}
\]

If all three groups contain one, (6) gives the exact value `a=54`.

Consequently, at the endpoint `a=57`, none of the three groups contains a full free triangle. Section 3 then permits at most six internal free edges per group, hence at most eighteen in total. Since `f=30`,

\[
\boxed{a=57\quad\Longrightarrow\quad
\text{at least twelve free }U\text{ edges join different groups}.} \tag{8}
\]

The remaining possibility in (8) has not been excluded. The proof of (7) relies on the two actual residual point capacities, not on a bound obtained by counting unconstrained endpoints in the other groups.

## 6. Scope

The new conclusions are the neighborhood forest, the coupled degree bound (2), the induced-degree bound (4), the three fixed containers for internal free edges, the conditional exclusion (7), and the remaining cross-group requirement (8). They go beyond the global edge and degree moments in the preceding note.

They do not yet contradict all completions with `a=48,51,54,57`, nor all completions with `a=57`. The remaining cross-group free edges and their common-neighbor constraints still have to be addressed. The `r=3` sector, the `K_{3,3}` branch, and the full `t=6` problem remain open after this note.
