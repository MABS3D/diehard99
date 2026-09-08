# Empty skeleton with three complete labels: local matching constraints

Date: 2026-09-08. Method: direct counting, the quotient identity, and the local matching property of an SRG with parameters (99,14,1,2). No enumerator, solver, phase scan, mathematical program, or Lean decision procedure was used.

**Scope.** This note adds necessary constraints to the three-complete-label case of `LOGIC-T6-EMPTY-FULL-LABELS-2026-09-08.md`. It does not exclude that case, the empty skeleton, or t=6. The earlier note's three-column phase normal form is consistent as an isolated array. No full completion satisfying the further constraints below has been constructed or ruled out.

## 1. The three disjoint neighbourhoods

Let the skeleton be N=0, and let P be the set of six triangle-orbit points. A nontriangle orbit v has label e_v contained in P and size m_v. The quotient matrix D on the 27 nontriangle orbits satisfies

\[
D^2+D=12I+6J-M^{\mathsf T}M,\qquad MD=6J-3M.
\tag{1}
\]

Every row of D has exactly two entries 2 and 10−m_v entries 1. Each point lies in twelve labels, and each pair of points lies in six labels. These are the conventions of the preceding note and `LOGIC-T6-GAINS-2026-09-08.md`.

Suppose u_1,u_2,u_3 are the three complete-label orbits. Their D-neighbourhoods S_1,S_2,S_3 are disjoint six-element sets and avoid all three complete-label orbits. Write

\[
S_i=P_i\mathbin{\dot\cup}Q_i,\qquad
P_i=\{a_i,b_i\},\quad |Q_i|=4,
\]

where D_{u_i v}=2 on P_i and D_{u_i v}=1 on Q_i. Here P_i is a set of block orbits, whereas P is the six-point set. Let T be the six remaining block orbits. Thus

\[
\{u_1,u_2,u_3\}\mathbin{\dot\cup}S_1
\mathbin{\dot\cup}S_2\mathbin{\dot\cup}S_3
\mathbin{\dot\cup}T
\]

partitions the 27 nontriangle orbits. Every orbit in T avoids all three complete-label orbits in D.

For r_i=D\mathbf e_{u_i}, equation (1) gives the exact identity

\[
Dr_i=12\mathbf e_{u_i}+6\mathbf1-m-r_i,
\tag{2}
\]

where m=(m_v)_v. In particular, for v distinct from u_i,

\[
\boxed{\quad
\sum_{x\in S_i}D_{u_i x}D_{xv}
=6-m_v-D_{u_i v}.
\quad}
\tag{3}
\]

For v in T, or in S_j with j different from i, the final term is zero. This is the remaining weighted interaction between each complete orbit's neighbourhood and the other blocks; disjointness of S_i does not remove it.

## 2. Point incidence and the missing-point sets

The (p,u_i) entry of MD in (1) reads

\[
2\mathbf1_{p\in e_{a_i}}+2\mathbf1_{p\in e_{b_i}}
+\sum_{v\in Q_i}\mathbf1_{p\in e_v}=3.
\tag{4}
\]

In particular, the labels of the two double neighbours are disjoint. Put

\[
A_i=e_{a_i},\qquad B_i=e_{b_i},\qquad
O_i=P\setminus(A_i\cup B_i).
\]

Equation (4) has the following pointwise consequences:

* Each point in A_i union B_i belongs to exactly one label in Q_i.
* Each point in O_i belongs to exactly three labels in Q_i.

These statements involve occurrences in distinct block columns; repeated labels still count with their multiplicities.

## 3. The six local partners and the unique remaining triangle

Let z be one of the three vertices of the complete orbit u_i. Its six triangle-orbit neighbours are mutually nonadjacent, since N=0. The graph induced by the fourteen neighbours of z is a perfect matching: each neighbour has exactly one common neighbour with z because lambda=1.

Consequently, each of these six triangle-orbit neighbours must be paired with a different nontriangle neighbour of z. There are exactly eight nontriangle neighbours of z: two in each orbit of P_i and one in each orbit of Q_i. Six of them supply the six partners. The remaining two must be adjacent to one another. They lie in distinct nontriangle orbits, since every nontriangle orbit is an independent set.

Thus there is exactly one triangle through z whose other two vertices are both in nontriangle orbits. Under the order-three action, the three such triangles through the vertices of u_i form a single triangle orbit. They determine one unordered pair of distinct block orbits in S_i. Any proposed lift must realize that one pair and must not introduce an additional triangle through u_i using only nontriangle vertices.

For any subset R of the six points, the partners of its |R| triangle-orbit neighbours must lie in block orbits whose labels meet R. Counting their available vertices proves the necessary Hall inequalities

\[
\boxed{\quad
|R|\le
\sum_{\substack{v\in S_i\\e_v\cap R\ne\varnothing}}
D_{u_i v}
\quad(R\subseteq P).
\quad}
\tag{5}
\]

This uses only a necessary support condition for the actual vertex matching. It does not assert that these inequalities suffice to choose compatible orbit phases.

Two useful immediate consequences are:

* Points in O_i have no partner available in either double-neighbour orbit. There are only four single-neighbour vertices, so |O_i|≤4, or equivalently |A_i union B_i|≥2.
* Applying (5) with R=P shows that the total D-capacity of empty-label neighbours in S_i is at most two.

The earlier note also proves that u_i cannot lie on a triangle of the weight-2 graph. That exclusion follows from the same unique-remaining-triangle constraint but is not repeated as a new result here.

## 4. Missing-point sets from different neighbourhoods meet at most once

After deleting the three complete labels, any pair of distinct points p,q occurs together in exactly three of the remaining 24 labels.

If p and q both belong to O_i, each belongs to three of the four columns in Q_i. Their sets of columns therefore intersect in at least two columns. If the same pair also belonged to O_j with i different from j, it would occur in at least two columns of Q_j as well. The sets Q_i and Q_j are disjoint, so this would give at least four remaining common labels, contradicting the exact budget of three.

Hence

\[
\boxed{|O_i\cap O_j|\le1\qquad(i\ne j).}
\tag{6}
\]

This restriction couples the three disjoint D-neighbourhoods without choosing or scanning any label profile.

For clarity, point counts give one further exact bookkeeping identity. A point p belongs to two labels in S_i when p is not in O_i, and to three labels when p is in O_i. It belongs to nine labels after the three complete columns are removed. Therefore

\[
\#\{v\in T:p\in e_v\}
=3-\#\{i:p\in O_i\}.
\tag{7}
\]

## 5. A double neighbour cannot have an empty label

This observation needs a complete orbit u and N=0, but not three complete orbits. Fix a vertex z in u. A double-neighbour orbit a contributes two neighbours of z. If its label were empty, neither vertex could be paired with a triangle-orbit neighbour in the local matching of Section 3. They would therefore occupy both remaining places. But those two vertices are in the same independent orbit a, so they cannot form the required remaining edge. This is impossible.

More precisely, one or two of the vertices supplied by each double-neighbour orbit must be used as fan partners. If its label is a singleton, it supplies exactly one fan partner: it supplies at least one by the preceding argument, and at most one because there is only one available fan point in its label.

Consequently, every double neighbour of a complete orbit has a nonempty label. When both double neighbours have singleton labels, their two unused vertices form the unique remaining edge. The two singleton labels are disjoint by (4), so write them as {p} and {q}, with p different from q. Call the corresponding block orbits a and b. They satisfy D_ab≥1. The complete-row identity (3), applied at v=a, also gives 2D_ab≤6−1−2=3. Therefore

\[
D_{ab}=1.
\tag{8}
\]

All four single-neighbour vertices of z are fan partners in this case.

## 6. Two singleton double neighbours: forced supports when q=3

Return to exactly three complete orbits, and suppose that one of them, u=u_i, has double-neighbour labels {p} and {q}. Set

\[
O=P\setminus\{p,q\},\qquad |O|=4,
\]

and abbreviate S_i to S and Q_i to Q. Equation (4) says that each point of O lies in three of the four columns of Q. Thus the total incidence on O in Q is twelve. Each pair of points of O occurs in at least two columns of Q, so Q contributes at least twelve pair occurrences on O.

Remove the three complete columns. Each point of O then has nine occurrences, and each pair of points of O has three occurrences. After also removing S, the remaining eighteen columns have exactly

\[
4\cdot9-12=24
\]

point incidences on O. If n_v=|e_v\cap O| for these eighteen columns, then

\[
\binom{n_v}{2}\ge n_v-1,
\]

with equality exactly when n_v is 1 or 2. Their total number of pair occurrences on O is therefore at least 24−18=6. The total available pair budget after deleting the complete columns is exactly

\[
\binom42\cdot3=18.
\]

The lower bounds twelve from Q and six from the other eighteen columns already sum to eighteen. Equality holds everywhere. It follows that:

* Every pair of points of O occurs in exactly two columns of Q.
* Each of the other eighteen columns meets O in exactly one or two points.
* Each pair of points of O occurs in exactly one of those eighteen columns.

Each point of O is absent from exactly one Q-column. No two points can be absent from the same column: such a pair would occur together in the other three Q-columns, contrary to the exact value two. The four missing positions are therefore distinct. Consequently the four intersections e_v intersect O, for v in Q, are exactly the four three-point subsets of O, each once.

The points p and q each occur in exactly one Q-column by (4). Thus every Q-label has size at least three, and their total size is

\[
\sum_{v\in Q}m_v=12+2=14.
\tag{9}
\]

## 7. The exact induced weighted graph: P4 disjoint union K2

We now derive the entire restriction of D to the six block orbits S={a,b} union Q. This uses (3), (8), and (9).

For a, whose label size is one and whose edge to u has weight two, equation (3) gives

\[
\sum_{x\in S}D_{ux}D_{xa}=6-1-2=3.
\]

The term x=b contributes 2D_ba=2. Hence

\[
\sum_{v\in Q}D_{va}=1.
\]

Thus a has exactly one neighbour in Q, with weight one. Denote it by Q_a. Likewise b has exactly one neighbour Q_b in Q, also with weight one.

For a column v in Q, equation (3) becomes

\[
2D_{av}+2D_{bv}
+\sum_{w\in Q}D_{wv}=5-m_v.
\tag{10}
\]

Because m_v≥3, its right side is at most two. Therefore Q_a and Q_b are distinct: a common column would give at least four on the left. At each of Q_a and Q_b, the double-neighbour contribution already equals two. Equation (10) then forces m_{Q_a}=m_{Q_b}=3, and both have no D-neighbour in Q.

Summing (10) over all four columns of Q gives, by (9),

\[
2+2+2\sum_{\{v,w\}\subset Q}D_{vw}
=20-14=6.
\]

Therefore the total D-weight of unordered edges within Q is exactly one. This single weight-one edge cannot touch Q_a or Q_b, so it joins the two remaining columns. At either endpoint, (10) has left side one, forcing label size four. Call these columns Q_p and Q_q: one contains p and the other contains q. They each contain a different three-point subset of O, as proved above.

Thus all nonzero entries of D restricted to S are precisely the four weight-one edges

\[
\boxed{\quad
Q_a-a,\quad a-b,\quad b-Q_b,\quad Q_p-Q_q.
\quad}
\tag{11}
\]

Equivalently, D[S] is a path on four vertices and a disjoint edge, with every displayed edge of weight one. Its Q-label sizes are exactly 3,3,4,4.

**Excluded subcase.** Under these hypotheses, p and q cannot occur in the same Q-column. They must be split between Q_p and Q_q. This excludes that entire support subcase without a label census or a phase search. It does not exclude the remaining configuration (11).

## 8. The remaining obstruction

The preceding note forces the six phase rows on the complete columns to be

\[
(1,\omega^a,\omega^{c-a}),\qquad
a\in\mathbb F_3,\quad c\in\{0,1\}.
\]

A completion must simultaneously provide the other 24 incidence columns, the real weighted interactions (3), and the actual local matchings in Section 3. Its nontrivial-character matrices must still satisfy

\[
YY^*=12I_6,\qquad YF=0,\qquad
F^2+F=12I_{27}-Y^*Y,
\]

with positive cube-root entries on the incidence support and the prescribed positive/negative cube-root entries of F at D-weights 1/2.

Equations (5) and (6) are additional necessary conditions for this completion problem. Sections 5–7 further exclude empty double neighbours and one support subcase with two singleton double neighbours; in the remaining singleton case they force (11). These deductions have not produced a contradiction for all three-complete-label configurations. The unresolved issue is the simultaneous existence of the 24 remaining columns and their orbit matchings, including exactly one nontriangle-only triangle through each vertex of a complete orbit. No claim of closure is made for q=3, N=0, or t=6.
