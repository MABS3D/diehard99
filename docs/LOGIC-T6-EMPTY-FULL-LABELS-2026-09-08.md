# Empty skeleton: a bound and a phase normal form for complete labels

Date: 2026-09-08. Method: local counting and exact cube-root identities. No enumeration, solver, phase scan, mathematical program, numerical calculation, or Lean decision procedure was used.

**Proved:** when N is empty, there are at most three blocks carrying the complete six-point label. If there are three, their incidence phases have a forced six-row normal form described below. A complete-label block cannot lie on a three-cycle of the weight-2 graph.

**Not proved:** these facts exclude all complete labels, or exclude the empty-skeleton case. The three-column phase normal form is itself consistent. This note is a restriction on a subcase, not a closure of N=0 or t=6.

## 1. Setting

For the empty skeleton, the real and nontrivial-character equations are

\[
MM^{\mathsf T}=6I+6J,\qquad
D^2+D=12I+6J-M^{\mathsf T}M,
\]

\[
YY^*=12I_6,\qquad YF=0,\qquad
F^2+F=12I_{27}-Y^*Y.
\tag{1}
\]

The support of Y is M; its nonzero entries are cube roots of unity. An entry Fuv is zero, a positive cube root, or a negative cube root according as Duv is 0,1,2. Both D and F have zero diagonal. Each D-row has two entries 2 and 10−m entries 1, where m is its label size. These conventions and the character equations are derived in `docs/LOGIC-T6-GAINS-2026-09-08.md`.

Every point lies in twelve labels and every pair of points in six labels. A label is **complete** when it contains all six points. Distinct copies are distinct blocks.

## 2. At most three complete labels

If u,v are distinct complete-label blocks, then their label intersection has size 6. The off-diagonal real equation in (1) gives

\[
(D^2)_{uv}+D_{uv}=0.
\]

Nonnegativity implies Duv=0 and (D²)uv=0. Therefore their nonzero row supports are disjoint.

A complete-label row has exactly two entries 2 and four entries 1, hence six nonzero neighbours. If there are q complete-label blocks, their q supports of size six are pairwise disjoint, and avoid all q complete-label blocks. Consequently

\[
6q\le27-q,
\]

so q≤3. This is a local support argument; it does not use the closed power-trace calculations.

## 3. Three complete labels force an affine phase pattern

Suppose u₀,u₁,u₂ are three complete-label blocks. Their disjoint supports also imply (F²)uᵢuⱼ=0, while Fuᵢuⱼ=0. Equation (1) shows that their three columns of Y are pairwise orthogonal. Each has squared norm 6.

Since N=0, the triangle-orbit representatives can be changed independently. Normalize the first of these columns to be identically 1. For each of the six points p, write its row on the three columns as

\[
(1,\omega^{a_p},\omega^{b_p}),\qquad a_p,b_p\in\mathbb F_3.
\tag{2}
\]

Orthogonality of the three columns says that each value of a, of b, and of b−a occurs exactly twice among the six rows. Here a sum of six cube roots is zero precisely when each root occurs twice.

The pairs (aₚ,bₚ) are all distinct. Otherwise two points p,q have the same normalized row in (2). The three complete columns then give three identical phase products for this point pair. But p,q have exactly six common incidence columns overall, and their orthogonality in YY*=12I requires each of the three phase products exactly twice. Three identical contributions are impossible.

Thus the six pairs form a six-element subset of the nine points of F₃². Its three-point complement has each a-value, each b-value, and each b−a value exactly once. Write the complement as (a,f(a)). The map f and the map a↦f(a)−a are both permutations of F₃. Translating b, normalize f(0)=0. The two remaining values of a cannot both be fixed, since f(a)−a would then be constant. They must be interchanged. Hence f(a)=−a before undoing the translation, and in general

\[
f(a)=-a+c.
\]

**Phase normal form.** The three omitted points are a line a+b=c. The six present rows are the other two parallel lines. After a translation of b, they can be written

\[
\boxed{\ (1,\omega^a,\omega^{c-a}),\qquad
a\in\mathbb F_3,\quad c\in\{0,1\}.\ }
\tag{3}
\]

No phase assignment was enumerated in this proof. The displayed array itself satisfies the required three-column orthogonality and has distinct projective rows, so this normal form is **not** a contradiction. The unresolved issue is compatibility with the other 24 incidence columns and the full matrix F.

## 4. A complete label cannot lie on a weight-2 triangle

This part is a direct argument in the original graph Γ, using λ=1. Every neighbourhood Γ(z) is a perfect matching on fourteen vertices, and therefore z belongs to exactly seven triangles.

Let u be a complete-label block. A vertex z∈u has one neighbour in each of the six triangle orbits. These six neighbours are mutually nonadjacent, since N=0. Each must be paired with a distinct nontriangle neighbour in Γ(z). Thus six of the seven triangles through z already contain a triangle-orbit neighbour, leaving exactly one triangle through z with only nontriangle vertices.

Suppose u belongs to a three-cycle u,v,w of the weight-2 graph. The vertex z has two neighbours in v and two in w. Adjacency between the three vertices of v and the three of w is K3,3 with one perfect matching removed. Between the selected two vertices on either side, at most two of the four possible edges can be missing. At least two remain. They form at least two distinct triangles through z using only nontriangle vertices, a contradiction.

Therefore no complete-label block lies on a weight-2 three-cycle. This is additional to the support bound q≤3 and uses the lift geometry rather than only the real quotient.

## 5. Scope

The open cases include configurations with no complete label, with one or two complete labels, and the remaining compatibility problem under normal form (3). No global contradiction for the empty skeleton was obtained here. The known character spectrum and modular reductions were reviewed as background, but no new exclusion was inferred merely from their consistent multiplicities or from the previously closed trace identities.
