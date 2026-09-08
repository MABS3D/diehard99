# The label matching theorem: P3 and P2 near-star configurations cannot lift

Date: 2026-09-08. Method: a direct proof using the local graph condition λ=1 (Section 4), also checked independently through the nontrivial order-three character (Sections 1–3). No enumerator, solver, phase scan, numerical calculation, mathematical program, or Lean decision procedure was used.

**Result.** For any actual t=6 order-three configuration, the graph induced by each block label inside the triangle-orbit skeleton has maximum degree at most 1. Applying this to the near-star skeleton excludes **every P3 hub partition and every P2 hub partition**, regardless of the external label design or the unspecified quotient entries. In particular, all three P3 designs left in the earlier note are impossible as lifts to the original graph.

The near-star P1 partition is not excluded here. This does not close all of t=6. The theorem is a necessary condition for an actual order-three lift; it must not be misreported as a contradiction derived solely from the real quotient identities.

## 1. Real quotient and nontrivial character

Let Γ be a putative srg(99,14,1,2) with a fixed-point-free automorphism of order 3 in the t=6 branch. The six triangle orbits form a skeleton N. The other 27 orbits, called blocks, have labels eᵤ recording which triangle orbits they meet. Write M for the binary incidence matrix of these labels, and D for the nontriangle block of the real quotient. The real equations used below are

\[
MM^{\mathsf T}=6J+6I-5N-N^2,\tag{1}
\]

\[
\sum_{j:p\in e_j}D_{ju}
=6-3[p\in e_u]-|e_u\cap N(p)|.\tag{2}
\]

Let ω be a primitive cube root of unity. On its nontrivial character space the adjacency matrix has the Hermitian block form

\[
\mathcal H=
\begin{pmatrix}-I+G&Y\\Y^*&F\end{pmatrix}.
\]

The support of G is N, with unit cube roots on its edges. The support of Y is M, again with unit cube roots. The entry Fⱼᵤ is zero when Dⱼᵤ=0, a positive cube root when Dⱼᵤ=1, and a negative cube root when Dⱼᵤ=2. In particular

\[
|F_{ju}|=[D_{ju}\ne0]\le D_{ju}.\tag{3}
\]

The graph equation gives H²+H=12I on the nontrivial character. Its two relevant block equations are

\[
YY^*=12I+G-G^2,\qquad YF=-GY.\tag{4}
\]

These equations, including the signs at weight-2 entries, are derived in `docs/LOGIC-T6-GAINS-2026-09-08.md`, Section 1. They are necessary for a lift of the real quotient, and concern information absent from its weight matrix D.

## 2. A skeleton edge inside a label has a forced phase

Suppose p,q∈eᵤ and p is adjacent to q in N. Let c be their number of common neighbours in N. Equation (1) gives

\[
(MM^{\mathsf T})_{pq}=1-c.
\]

The block u contributes 1 to this entry. Consequently c=0 and u is the **unique** block whose label contains both p and q. Since p,q have no common skeleton neighbour, (G²)pq=0. The (p,q) entry of the first equation in (4) is therefore

\[
Y_{pu}\overline{Y_{qu}}=G_{pq}.
\]

Multiplying by the unit Yqu yields the alignment identity

\[
G_{pq}Y_{qu}=Y_{pu}.\tag{5}
\]

No choice of phases was made in deriving (5). In particular no global assumption about flatness of the skeleton gains is needed.

## 3. Every label induces a matching and isolated vertices

**Theorem (label matching).** For each block u and every p∈eᵤ,

\[
|N(p)\cap e_u|\le1.
\]

Equivalently, N[eᵤ] is a union of disjoint edges and isolated vertices.

**Proof.** Put d=|N(p)∩eᵤ|. In the (p,u) entry of GY, every nonzero summand corresponds to a point q∈N(p)∩eᵤ. By (5), each of those summands equals the same unit Ypu. Hence the second equation in (4) gives

\[
\sum_{j:p\in e_j}Y_{pj}F_{ju}=-dY_{pu}.
\]

The absolute value of the right side is d. The triangle inequality, (3), and the real point equation (2) give

\[
d
\le\sum_{j:p\in e_j}|F_{ju}|
\le\sum_{j:p\in e_j}D_{ju}
=3-d.
\]

Thus 2d≤3. Since d is an integer, d≤1. ∎

The inequality is deliberately stated with D-weight as an upper bound. A weight-2 quotient entry contributes a complex unit of modulus 1, so replacing that bound by an equality would be incorrect; the upper bound is sufficient for the conclusion.

## 4. Independent local proof in the original graph

This gives the same obstruction without matrix norms.

If p,q are adjacent skeleton vertices both belonging to eᵤ, Section 2 shows that they have no common triangle orbit and that u is their unique common block orbit. Each vertex of u has exactly one neighbour in triangle orbit p and exactly one neighbour in triangle orbit q, since the incidence entries are 1. The adjacency between p and q is also a perfect matching, since Npq=1.

For an adjacent pair of vertices in orbits p and q, its unique common neighbour must lie in u. It cannot lie in p or q: a vertex on the other side has only one neighbour in that triangle orbit, namely the adjacent endpoint. There are no other common orbit candidates. The three edges of the p-to-q matching have three distinct common neighbours in u: each vertex of u has only one neighbour in p, and therefore cannot cover two of those edges. These are all three vertices of u. Consequently, for every z∈u, its neighbours in p and q are adjacent.

Now suppose the label contains two skeleton edges pq and pr with q≠r. Fix z∈u, and call its neighbours in p,q,r respectively pz,qz,rz. The preceding argument makes pz adjacent to both qz and rz. The adjacent vertices z,pz then have two distinct common neighbours qz,rz, contradicting λ=1. This proves the label matching theorem again.

## 5. Consequences for the near-star partitions

The near-star skeleton has edges hx,hy,ha,hb,hc,xy. Its seven hub columns are labelled by h and a partition of the three letters a,b,c, with additional pure {h} columns.

### P3

The quad label {h,a,b,c} induces a three-edge star, so the theorem excludes it. More explicitly, its hub-internal D-weight is 3−3=0, whereas the complex mixed equation at (h,Q) would require a sum of complex entries of modulus 3. Its left side vanishes identically. Thus **every P3 configuration is impossible**, including all three external designs in `docs/LOGIC-T6-NEARSTAR-2026-09-08.md`.

### P2

The label {h,a,b}, with the letters renamed if necessary, induces a two-edge star. Its hub-internal D-weight is 3−2=1, but the complex mixed equation requires modulus 2. Thus **every P2 configuration is impossible**, not merely the previously excluded cell-29 profile or its letter permutations.

### What remains in this family

The only possible near-star hub partition is therefore P1:

\[
\{h\}^4,\qquad \{h,a\},\qquad \{h,b\},\qquad \{h,c\}.
\]

Each of its nonsingleton hub labels induces one skeleton edge, which obeys the theorem. Its external labels contain one of x,y and a subset of {a,b,c}; those letters are mutually nonadjacent and adjacent to neither x nor y. The present label obstruction therefore does not eliminate those external labels or P1 as a whole.

## 6. Scope and relation to the earlier work

The previous P3 note correctly derived strong consequences for any real quotient D, including the saturated quad row and the three remaining external designs. It also correctly found that resubstituting the quad row into its **real** quadratic equation adds no contradiction. The present result uses the nontrivial character equation YF=−GY, or equivalently the local λ=1 condition before orbit collapse. It closes the lift question for P3 and P2 without contradicting the earlier real-quotient calculations.

The assumptions used are the standard t=6 orbit structure, binary triangle-to-block incidence, equations (1)–(4), and unit-modulus character entries. No list of skeletons, label designs, matching assignments, internal graph forms, or phase assignments is required.

This note does not exclude the near-star P1 family, other t=6 skeletons, or the t=6 branch altogether. The proof is mathematical and has an independent local reformulation; it is not a Lean formalization or a claim of external literature novelty.
