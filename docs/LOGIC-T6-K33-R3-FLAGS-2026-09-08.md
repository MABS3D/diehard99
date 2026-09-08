# The `r = 3` gain sector: a flag geometry and an integer edge window

Date: 2026-09-08.

This continues the `r=3` sector of [LOGIC-T6-K33-CONTINUATION-2026-09-08.md](LOGIC-T6-K33-CONTINUATION-2026-09-08.md), where `Z` is a `3` by `3` cube-root Hadamard matrix. The result is a concrete model of every core incidence and a new integer restriction on the remaining edges. **It does not exclude the sector.**

All constructions and inequalities below are by hand. No enumerator, phase scan, solver, or mathematical program was used. No symmetry of the unknown completion is assumed beyond the given fixed-point-free automorphism of order three.

## 1. The Hadamard normal form fixes the 18-vertex core

Multiplying rows and columns of `Z` by cube roots makes its first row and first column all one. Orthogonality forces the second row to contain `1,omega,omega^2`; permuting the last two columns fixes their order. The last row is then forced to have the reverse order, since it must be orthogonal to both preceding rows. Thus, after relabeling one part if needed, we can use

\[
Z_{x,m}=\omega^{-xm},\qquad x,m\in\mathbb F_3.
\]

Represent the three point-side triangle orbits by the nine points

\[
P=\{(x,y):x,y\in\mathbb F_3\},
\]

and the three line-side triangle orbits by the nine nonvertical lines

\[
L=\{\ell_{m,b}:y=mx+b,\quad m,b\in\mathbb F_3\}.
\]

The core graph has the following adjacency:

* Points with the same `x` form a triangle.
* Lines with the same slope `m` form a triangle.
* A point and a line are adjacent exactly when incident.

Indeed, the gain `omega^{-xm}` means `b-y=-xm`, which is precisely the incidence equation `y=mx+b`. The given order-three automorphism acts as

\[
(x,y)\mapsto(x,y+1),\qquad
\ell_{m,b}\mapsto\ell_{m,b+1}.
\]

This is a coordinate derivation of the core, not an appeal to a census or a uniqueness theorem about cubic graphs.

## 2. All 81 other vertices are three copies of the 27 flags

A flag is an incident point-line pair `(p,ell)`. There are 27 flags.

Every noncore vertex has exactly two core neighbors, because all real incidence columns have size two. The common-neighbor equations determine these pairs completely.

Two points in distinct vertical classes lie on exactly one of the nine nonvertical lines. They are nonadjacent in the core and have that one common core neighbor, so they have exactly one common noncore neighbor. Denote it by

\[
U_{p,\ell},
\]

where `p` is the third point of the line `ell`: its two core neighbors are the other two points of `ell`. Every nonvertical point pair has this form, giving 27 vertices of type `U`.

Dually, two nonparallel lines have their unique common core point. Their unique common noncore neighbor is

\[
V_{p,\ell},
\]

where `ell` is the third nonvertical line through their intersection `p`: its two core neighbors are the other two lines through `p`. This gives 27 vertices of type `V`.

For an incident point-line pair `(p,ell)`, the core edge has no common core neighbor. Its unique common neighbor is a noncore vertex

\[
X_{p,\ell}
\]

adjacent to `p` and `ell`. This gives 27 vertices of type `X`.

For comparison, a nonincident point-line pair already has two common core neighbors: the point of the line in the given vertical class, and the line of the given slope through the point. Thus it has no common noncore neighbor. Pairs within one vertical or parallel class already use their unique common neighbor inside their core triangle.

The 81 prescribed pairs therefore account for every noncore vertex, with no repetitions. We have the exact incidence model

\[
\boxed{U\sqcup V\sqcup X
=\text{three copies of the 27 flags}.}
\]

The three sets are preserved by the given order-three automorphism. This statement specifies incidence with the core; it does not specify the edges among the 81 vertices.

## 3. Some adjacencies are forbidden by saturated common-neighbor counts

For `U_{p,ell}`, the core line `ell` is nonadjacent to it and already shares its two point neighbors. Thus they cannot share any noncore neighbor. In particular, `U_{p,ell}` cannot be adjacent to any noncore vertex whose core label contains `ell`.

Dually, `V_{p,ell}` cannot be adjacent to any noncore vertex whose core label contains `p`.

Also, if `q` is a core point neighbor of a `U` vertex, that vertex cannot be adjacent to any `X_{q,k}`. The core edge `q X_{q,k}` already has the core line `k` as its unique common neighbor. A `U` vertex adjacent to both would create a second one. There is a dual statement for a `V` vertex and a core line.

These are restrictions on the actual flag vertices, including their orbit phases. They refine the real orbit incidence counts but do not yet force all remaining adjacencies.

## 4. Every noncore vertex has equally many `U` and `V` neighbors

For a noncore vertex `w`, let `d_U(w),d_V(w),d_X(w)` count its neighbors in the three noncore sets. Its noncore degree is twelve.

Let `alpha` be its number of point-side core neighbors. Its number of line-side core neighbors is `2-alpha`. Sum the common-neighbor counts of `w` with all nine core points. The strongly regular parameters give

\[
\sum_{p\in P}|N(w)\cap N(p)|
=\alpha+2(9-\alpha)=18-\alpha.
\]

The core contribution is `2alpha+3(2-alpha)=6-alpha`: each core point neighbor has two point-side core neighbors, and each core line neighbor has three. The noncore contribution is `2d_U(w)+d_X(w)`. Thus

\[
2d_U(w)+d_X(w)=12.
\]

The dual count gives `2d_V(w)+d_X(w)=12`. Hence

\[
\boxed{d_U(w)=d_V(w),\qquad d_X(w)+2d_U(w)=12.}\tag{1}
\]

Put `a=e(U,U)`. Summing (1) separately over the three sets gives

\[
e(V,V)=a,\qquad e(U,V)=2a,
\]

\[
e(U,X)=e(V,X)=324-4a,
\qquad e(X,X)=4a-162.\tag{2}
\]

All counts here are ordinary edges between actual vertices, not orbit weights.

## 5. Exactly 27 `U` edges share a core point

Fix a core point `p`. Its neighborhood induces seven disjoint edges, because the graph is 14-regular and every edge has exactly one common neighbor.

The two other points in its vertical class give one of these edges. The three incident core lines and the three vertices `X_{p,ell}` give three further edges, one for each incident line. The remaining six neighbors are the `U` vertices whose two-point labels contain `p`. Consequently those six vertices induce three disjoint edges.

There are nine core points. Distinct `U` vertices have distinct two-point labels, so a pair can share at most one core point. Therefore exactly

\[
9\cdot3=27
\]

edges within `U` join two labels sharing a point. Every `U` vertex has exactly two such neighbors, one at each of its point neighbors. The same assertion holds dually in `V`.

Write

\[
f=a-27
\]

for the number of `U` edges whose core pairs are disjoint.

## 6. A second moment and integer bounds

There are

\[
9\binom62=135
\]

unordered pairs of `U` vertices sharing a core point. Of these, 27 are adjacent and 108 nonadjacent. There are `binom(27,2)-135=216` pairs with disjoint core labels, of which `f` are adjacent.

For a shared-point pair, its common core neighbors contribute one. Thus an adjacent such pair has zero common noncore neighbors, and a nonadjacent one has one. For disjoint labels, the corresponding noncore counts are one and two. Summing over all unordered `U` pairs therefore gives

\[
\sum_{w\in U\cup V\cup X}\binom{d_U(w)}2
=108+f+2(216-f)=540-f.
\]

Since the total of the `d_U(w)` is `27*12=324`, this is equivalent to

\[
\boxed{\sum_w d_U(w)^2=1458-2a.}\tag{3}
\]

The degree sums in the three strata, from (2), are

\[
\sum_U d_U=2a,\qquad
\sum_V d_U=2a,\qquad
\sum_X d_U=324-4a.\tag{4}
\]

For every integer `d`, the product of two consecutive integer offsets `(d-r)(d-r-1)` is nonnegative. Apply `(d-3)(d-4)>=0` to the 54 vertices in `U,V`, and `(d-5)(d-6)>=0` to the 27 vertices in `X`. Equations (3)–(4) give

\[
1458-2a\ge7(4a)-12\cdot54
+11(324-4a)-30\cdot27
=2106-16a.
\]

Thus `a>=324/7`, and integrality gives `a>=47`.

For the other direction, apply `(d-4)(d-5)>=0` on `U,V` and `(d-3)(d-4)>=0` on `X`. This gives

\[
1458-2a\ge9(4a)-20\cdot54
+7(324-4a)-12\cdot27
=864+8a,
\]

so `a<=297/5`, and hence `a<=59`.

The order-three automorphism preserves `U` and cannot fix an edge: an invariant two-element vertex set would contain a fixed vertex. Its action on the edges inside `U` therefore has orbits of length three. Thus `a` is divisible by three. Combining these conclusions gives

\[
\boxed{48\le e(U,U)=e(V,V)\le57,
\qquad e(U,U)\equiv0\pmod3.}\tag{5}
\]

In particular,

\[
\boxed{21\le f\le30,\qquad f\equiv0\pmod3.}\tag{6}
\]

Every completion in this sector must have at least 21 edges within `U` between disjoint core pairs, and the same number within `V`. The derivation uses integer polynomial inequalities uniformly; it does not scan possible degree lists or adjacency assignments.

## 7. What this establishes and what remains

The `r=3` phase sector fixes the core and all 81 core labels as three copies of a small affine flag geometry. It also forces the row balance (1), the edge ledger (2), the 27 shared-point edges, the exact second moment (3), and the narrower integer window (5)–(6).

No argument here supplies an upper bound of twenty on the disjoint-pair `U` edges, or otherwise contradicts the required window. The local forbidden adjacencies in Section 3 alone have not supplied such a bound. This is an explicit new necessary limit, not an exclusion of `r=3`.

The affine symmetries of the 18-vertex core must not be silently imposed on the unknown edges among the 81 other vertices. Such an extension would require a uniqueness or invariance proof which is absent here. Averaging a proposed completion over those symmetries would also lose the required zero-one adjacency information.

The sector, the `K3,3` branch, and the full `t=6` problem therefore remain open after this note.
