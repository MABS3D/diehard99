# The near-star P3 hub quad: exact saturation and the remaining three designs

**Later result, same date:** the [label matching theorem](LOGIC-T6-P3-CONTINUATION-2026-09-08.md)
now excludes every P3 and P2 lift to the original graph. The real-quotient
deductions below remain valid; statements about the open P3 lift frontier
describe the earlier stage of this note. The full t=6 branch remains open.

Date: 2026-09-08. Method: pencil derivation from the quotient identities. No enumerator, solver, mathematical code, numerical experiment, or Lean decision procedure was used.

**Proved:** in a near-star t=6 configuration with hub partition P3, the unique hub quad forces exactly two external bare columns, six external pair columns, twelve external triple columns, and no external quad. Its row is completely determined. Up to exchanging the two sides and permuting the three letters, only three external label multisets remain. Their six-singleton outward matrix has constant column sums 3 and an explicit positive definite Gram matrix.

**Not proved:** these three remaining designs are impossible. The full t=6 case, the whole near-star family, and even P3 are not closed by this note. The forced quad row supplies no further contradiction upon resubstitution into its own quadratic column equation; that redundancy is proved explicitly below.

## 1. Hypotheses and notation

The skeleton has points h,x,y,a,b,c and edges hx,hy,ha,hb,hc,xy. The hub is h; a,b,c are called letters. Write N for its adjacency matrix. The quotient block matrices obey

\[
MD=6J-3M-NM,\qquad
D^2+D=12I+6J-M^{\mathsf T}M,\tag{1}
\]

\[
D\mathbf1=14\mathbf1-M^{\mathsf T}\mathbf1.
\]

Here M is the 6 by 27 label-incidence matrix. The symmetric 27 by 27 matrix D has zero diagonal and entries in {0,1,2}. The diagonal reading of (1) gives, for a block u with label size mᵤ,

\[
\sum_jD_{uj}^2=18-m_u,\qquad
\sum_jD_{uj}=14-m_u.
\]

Subtracting these equations proves that each row has exactly two entries equal to 2.

The point form of the first identity in (1) is

\[
\sum_{j:p\in e_j}D_{uj}
=6-3[p\in e_u]-|e_u\cap N(p)|.\tag{2}
\]

The near-star coverage matrix, determined by the skeleton, gives seven hub columns, ten x-side columns, and ten y-side columns. Every column contains exactly one of h,x,y. Each letter occurs in five columns on each external side. Each pair of letters occurs in five columns overall.

For P3 the seven hub columns consist of six pure {h} singletons and one quad

\[
Q=\{h,a,b,c\}.
\]

Every external column therefore has label {x}∪L or {y}∪L with L⊆{a,b,c}. Its letter degree d=|L| ranges from 0 to 3. We call these columns bare, pair, triple, or quad according as d=0,1,2,3. These names include the side point in the label size.

Sources fixing these conventions are `agent-reports/nearstar-integrality.md`, Sections 0–3; `agent-reports/nearstar-spectral.md`, Section 1.1; and `flood-spectrum.tex`, the zero-diagonal lemma at line 2431 and Rounds 35, 40, 41. No census entry or census size is a premise.

## 2. The quad row saturates the bare-column capacity

For d=0,1,2,3, let n_d be the number of external columns of letter degree d. Coverage gives

\[
\sum_d n_d=20,\qquad
\sum_d d\,n_d=30,\qquad
\sum_d\binom d2 n_d=12.\tag{3}
\]

The last equation holds because each of the three letter pairs has total coverage 5 and already occurs once in the hub quad Q. Using

\[
1-d+\binom d2=
\begin{cases}1&d=0\text{ or }3,\\0&d=1\text{ or }2,\end{cases}
\]

equations (3) yield

\[
n_0+n_3=2.\tag{4}
\]

Put rⱼ=DQj. Equation (2) at h gives zero total weight from Q into the hub class, so Q has no D-neighbour there. Its outward weight is 10. At each letter, (2) gives 6−3−1=2. Hence

\[
\sum_{j\notin H}r_j=10,
\qquad
\sum_{j\notin H}d_jr_j=6.\tag{5}
\]

Subtracting gives

\[
\sum_{d_j=0}r_j
=4+\sum_{d_j\geq2}(d_j-1)r_j\geq4.\tag{6}
\]

But rⱼ≤2 and (4) implies n₀≤2, so the left side is at most 4. Every inequality is therefore an equality. In particular:

- n₀=2 and n₃=0;
- Q has weight 2 to both bare columns;
- Q has weight zero to every triple column.

Equations (3) now give n₁=6 and n₂=12. The two bare entries already use both weight-2 entries of the Q row. The remaining row weight is 6, all on six pair columns, each with entry at most 1. Thus every such entry is 1.

**Theorem 1 (P3 saturation).** The external size profile is exactly

\[
(\#\text{bare},\#\text{pair},\#\text{triple},\#\text{quad})
=(2,6,12,0),
\]

and the complete quad row is

\[
D_{Qj}=\begin{cases}
0&j\text{ is a hub column},\\
2&j\text{ is bare},\\
1&j\text{ is a pair column},\\
0&j\text{ is a triple column}.
\end{cases}\tag{7}
\]

This rules out any P3 label design containing an external quad. It is a uniform consequence of the equations, without a list of cells.

Each letter pair now occurs on exactly four external triple columns. A given letter consequently occurs on eight triple columns, and its total external occurrence count is ten. There are therefore exactly two pair columns for each letter.

## 3. Three external designs, obtained by coverage alone

On one side, let b be the bare-column count, pₗ the number of pair columns with letter l, and tₗ the number of triple columns omitting l. There are ten columns and fifteen letter occurrences on that side. Hence

\[
\sum_l p_l=5-2b,\qquad
\sum_l t_l=5+b.
\]

The occurrence count of letter l is 5, giving

\[
t_l=b+p_l.\tag{8}
\]

On the opposite side, the corresponding parameters obey

\[
b'=2-b,\qquad p'_l=2-p_l,\qquad t'_l=4-b-p_l.\tag{9}
\]

In particular 0≤pₗ≤2. If the two bare columns lie on one side, exchange the sides so that b=2. Then Σpₗ=1, and relabel the letters so that the only pair on that side is c. If the bare columns are split, b=1 and Σpₗ=3; either the three pₗ are all 1, or one is 0 and another is 2, forcing the third to be 1. These are exhaustive consequences of the displayed bounds, not a computer enumeration.

The three resulting label multisets are as follows. Entries give multiplicities, with the side point suppressed; `ab` denotes an external triple label containing that side point and letters a,b.

| Design | Side | bare | a | b | c | ab | ac | bc |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| I | X | 2 | 0 | 0 | 1 | 3 | 2 | 2 |
| I | Y | 0 | 2 | 2 | 1 | 1 | 2 | 2 |
| II | X | 1 | 1 | 1 | 1 | 2 | 2 | 2 |
| II | Y | 1 | 1 | 1 | 1 | 2 | 2 | 2 |
| III | X | 1 | 2 | 1 | 0 | 1 | 2 | 3 |
| III | Y | 1 | 0 | 1 | 2 | 3 | 2 | 1 |

**Theorem 2.** Every P3 near-star configuration has one of these three external label multisets, up to the stated symmetries. This is a classification of necessary label data, not an assertion that a compatible matrix D exists for any of them.

## 4. Constant flow from the six singletons

Let B be the 6 by 6 D-submatrix on the pure {h} singletons, and U the 6 by 20 D-submatrix from those singletons to external columns. The Q column vanishes on these six rows.

Equation (2) gives

\[
B\mathbf1=3\mathbf1,\qquad
U\mathbf1=10\mathbf1.
\]

For an external column j of total label size mⱼ=1+dⱼ, its total hub flow is 6−mⱼ=5−dⱼ. By (7), the quad contributes 2−dⱼ. Therefore

\[
U^{\mathsf T}\mathbf1=3\mathbf1.\tag{10}
\]

Each singleton row also has weight 5 into each side and weight 5 into each letter class.

The singleton block of (1) now reads

\[
UU^{\mathsf T}=12I_6+5J_6-B-B^2.\tag{11}
\]

Here B has zero diagonal and entries in {0,1,2}. Its weighted degree is 3 at every vertex. Its support is connected: a component cannot have one vertex; a two-vertex component would require an entry 3; and the number of vertices in any weighted 3-regular component is even, by the degree sum. Two components would therefore require at least eight vertices, while only six are available.

All eigenvalues of B lie in [−3,3], and its eigenvalue 3 is simple by connectedness and nonnegativity. On the constant vector (11) has eigenvalue 30. On its orthogonal complement, the eigenvalues are

\[
12-\lambda-\lambda^2=(3-\lambda)(\lambda+4)>0.
\]

Consequently **UUᵀ is positive definite and U has row rank 6**. The Gram nonnegativity condition on the internal graph does not provide a contradiction here; this gives a precise reason.

There is also a useful column taxonomy. By (10), every column of U is either a permutation of (2,1,0,0,0,0), or a permutation of (1,1,1,0,0,0). If d₂ is the number of weight-2 edges of B, then U contains exactly 12−2d₂ columns of the first kind. Each internal weight-2 edge consumes two of the twelve available singleton-row weight-2 entries; each remaining entry belongs to one column of the first kind.

## 5. Why reusing the quad equation gives no additional contradiction

Write χp for the incidence vector of point p on the 27 block columns, and eQ for the coordinate vector of the hub quad. Equation (7) is equivalently

\[
De_Q=3e_Q+v,\qquad
v=2\chi_x+2\chi_y-\chi_a-\chi_b-\chi_c.\tag{12}
\]

At the quad itself, 3eQ cancels the three negative letter incidences; at a pure hub singleton the right side vanishes; at an external column it equals 2−dⱼ.

The point equations give

\[
D\chi_p=6\mathbf1-3\chi_p-\sum_{q\sim p}\chi_q.
\]

Substitution, using the near-star edges, yields

\[
Dv+4v=6\mathbf1-\chi_h-\chi_a-\chi_b-\chi_c.
\]

Thus (12) already implies

\[
(D^2+D)e_Q
=12e_Q+6\mathbf1-\chi_h-\chi_a-\chi_b-\chi_c,
\]

which is exactly the Q column of the quadratic equation in (1). No new restriction arises by enforcing this same column a second time.

Equivalently, the incidence row space im(Mᵀ) is D-invariant by the point equations. Projecting eQ onto ker(M) in (12) gives a vector in the eigenvalue-3 space. This agrees with the near-star spectrum; it is not a contradiction with that spectrum.

## 6. Remaining task and review limits

The necessary P3 system is now explicit: choose one of the three label designs in Section 3; a connected weighted 3-regular internal matrix B on six singletons; an integer matrix U with the row, column, letter, side, and Gram constraints above; and a symmetric external 20 by 20 D-block satisfying the remaining cross and external pair equations, the row weight-2 counts, and eventual lift constraints.

No compatible completion has been constructed, and no proof excluding all such completions has been obtained in this note. The three designs are not asserted to survive the full system. What is proved is the saturation theorem, the resulting three-design reduction, the constant singleton-column flow, and the exact redundancy of the quad-column quadratic equation.

The derivation was checked against both the diagonal constant 18−m and the weight-2 row count. In particular it uses the correct identity with **12I**, not 16I, and allows external quads until the saturation argument actually excludes them. It does not infer integer realizability from any LP feasibility record or impossibility from absence in a historical census.

## 7. Additional bounded reduction of the internal graph

The weight-2 edges of B form a matching: a vertex has weighted degree 3, so cannot meet two such edges. Their number j is between 0 and 3. The internal possibilities below follow by degree arguments; no graph generator is used.

- If j=0, B is a simple cubic graph on six vertices. Its complement is simple 2-regular, hence a six-cycle or two triangles. Accordingly B is the triangular prism or K3,3.
- If j=1, name the doubled edge ab. The sole weight-1 neighbours of a and b must be distinct vertices u,v among the other four. If they were the same, the remaining three core vertices would each require degree 3 within the four-vertex core, forcing that common neighbour to have core degree 3 although its two attachments leave only one unit. With u≠v, the core is K4 with edge uv deleted.
- If j=2, four vertices are endpoints of the doubled edges, and each has one remaining unit. The other two vertices u,v each need degree 3. They must be joined by a unit edge, since otherwise their six required units would exceed the four endpoint units available. Each of u,v then attaches to two endpoints. Either both doubled pairs lie within these two groups, or both run between them.
- If j=3, the unit edges form a perfect matching disjoint from the doubled perfect matching. Their union is a six-cycle alternating weights 2 and 1. A two-cycle component would require the two matchings to share an edge, which is forbidden; this also rules out a four-cycle plus two-cycle.

Thus there are six internal weighted graph forms up to relabelling. This is an exact reduction of the internal data, not an assertion of compatible outward realizations.

### A saturated cut in the two-triangle form

Consider the j=2 form consisting of two triangles with edge weights 2,1,1, joined by a unit bridge between their degree-2 vertices. Let z have value +1 on the first triangle and −1 on the second. Then zᵀ1=0, ||z||²=6,

\[
z^{\mathsf T}Bz=14,\qquad
\|Bz\|^2=38.
\]

Equation (11) therefore gives

\[
\|U^{\mathsf T}z\|^2=12\cdot6-14-38=20.
\]

Every column of U has total weight 3. Its inner product with z is consequently an odd integer, and has square at least 1. There are twenty columns, so equality forces each inner product to be +1 or −1.

**Cut rigidity.** Every external column sends its total singleton weight 3 as weights 1 and 2 into the two triangles. A column of type (2,1) joins the groups; a column of type (1,1,1) is not confined to one group. Since each singleton row sends weight 5 into each side and each letter class, each of those ten-column classes contains exactly five columns of either orientation.

This is an additional necessary condition on that internal form. It does not exclude it: the argument ends at a balanced column-colouring requirement, not an impossibility proof.
