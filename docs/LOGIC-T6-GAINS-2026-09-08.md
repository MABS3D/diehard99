# The nontrivial order-three character and a gain restriction for `t = 6`

Date: 2026-09-08.

**Result.** The nontrivial character gives an exact additional matrix equation for the phases of an order-three lift. In the `N = K3,3` branch, it forbids any pair of proportional rows or columns in the `3` by `3` matrix of triangle-orbit gains. It also determines the multisets of incidence gains from that matrix. These conditions characterize the feasibility of the triangle principal block, but do not settle the mixed and nontriangle blocks. **The `t = 6` branch remains open in this note.**

The arguments are by hand. No enumerator, solver, symbolic algebra program, numerical matrix calculation, or table of phase assignments was used. The constructions below are explicit algebraic prescriptions.

## 1. Deriving the complex quotient

Let `omega` be a primitive cube root of unity, so `1+omega+omega^2=0`. Label each orbit of the fixed-point-free automorphism by the elements of `Z/3Z`, with the automorphism adding one.

For two orbits `i,j`, write their adjacency block as

\[
X_{ij}(a,b)=f_{ij}(b-a),\qquad f_{ij}:\mathbb Z/3\mathbb Z\longrightarrow\{0,1\}.
\]

The trivial character gives the real quotient entry `B_ij=sum_t f_ij(t)`. On the nontrivial character, the block acts by

\[
H_{ij}=\sum_t f_{ij}(t)\omega^t.
\tag{1}
\]

Thus:

* A zero entry of `B` gives a zero entry of `H`.
* An entry one gives `omega^a`, where `a` is its single allowed difference.
* An entry two gives `-omega^a`, where `a` is its single missing difference.
* A triangle-orbit diagonal gives `omega+omega^2=-1`; a nontriangle diagonal gives zero.

Symmetry of the original graph gives `H_ji=conjugate(H_ij)`, so `H` is Hermitian over `Z[omega]`. Changing the chosen initial vertex in an orbit conjugates `H` by a diagonal matrix of cube roots; this is the usual switching freedom.

The original graph equation is `X^2+X=12I+2J`. The all-ones matrix is zero on a nontrivial character space, so

\[
\boxed{H^2+H=12I_{33}.}
\tag{2}
\]

For `t=6`, the diagonal is minus one on six triangle orbits and zero elsewhere. Hence `trace H=-6`. The roots of the polynomial in (2) are three and minus four; trace and dimension give

\[
\operatorname{spec}(H)=\{3^{18},(-4)^{15}\}.
\tag{3}
\]

The real quotient row taxonomy gives twelve nonzero entries off the diagonal in every row of `H`, all of modulus one. Accordingly, its diagonal squared norms are thirteen on triangle rows and twelve on the other rows, exactly as required by (2).

Writing the two blocks as

\[
H=\begin{pmatrix}-I_6+G&Y\\Y^*&F\end{pmatrix},
\]

the support of `G` is `N`, with cube-root entries on its edges. The support of `Y` is the real binary incidence matrix `M`, again with cube-root nonzero entries. The matrix `F` has positive cube-root entries at the one-entries of `D` and negative cube-root entries at its two-entries. The three equations are

\[
YY^*=12I_6+G-G^2,
\tag{4}
\]

\[
YF=-GY,
\tag{5}
\]

\[
Y^*Y=12I_{27}-F^2-F.
\tag{6}
\]

These equations concern phases which the real quotient does not record. They are not an extra trace identity of `B`.

Conversely, suppose a real quotient with the required row sums and diagonal types is given, and phases of the forms in (1) satisfy (2). Each phase prescribes the unique one-entry circulant block or the unique missing matching in a two-entry block. Together with the fixed diagonal blocks, these give a simple symmetric adjacency matrix on 99 vertices. Fourier decomposition on the orbit coordinate gives `B`, `H`, and `conjugate(H)` as its three components. The real and complex equations then imply the full graph equation. Thus the phase equations represent the actual remaining lift conditions; satisfying only one of their blocks is insufficient.

## 2. What the immediate congruences say

These checks supply consistency conditions, not a contradiction.

Modulo `pi=1-omega`, the ring becomes `F3`, and

\[
H\equiv B\pmod\pi.
\]

In particular, the negative phase at a quotient two-entry reduces to two, and the diagonal minus one reduces to the quotient diagonal two. Equation (2) reduces to an idempotent equation up to sign, with distinct roots zero and minus one. The characteristic polynomial gives rank fifteen. This agrees with the real quotient: its spectrum for `t=6` is `14,3^18,(-4)^14`, which also reduces to zero with multiplicity eighteen and minus one with multiplicity fifteen.

Modulo two, the ring is `F4`, because `x^2+x+1` is irreducible over `F2`. Conjugation becomes its Frobenius automorphism. Equation (2) becomes `H^2=H`, a Hermitian idempotent of rank eighteen, consistent with (3).

Modulo seven, the ring has two `F7` components, interchanged by conjugation. In each component,

\[
(H-3I)^2=0,
\qquad \operatorname{rank}(H-3I)\le15.
\]

The rank bound follows from the vanishing of all sixteen-minors over the original ring, since `H-3I` has rank fifteen in characteristic zero. These restrictions do not by themselves contradict the dimension or entry pattern. No lattice or determinant obstruction completing `t=6` was established in this lane.

## 3. A local phase balance for triangle vertices

For two triangle vertices `u,v` in the quotient, every off-diagonal entry incident with either of them is a positive cube root of unity. Expanding the `(u,v)` entry of (2), with both diagonal entries minus one, gives

\[
\sum_{k\ne u,v}H_{uk}H_{kv}=H_{uv}.
\tag{7}
\]

If `u,v` are adjacent in `N`, the real quotient equation says that there is exactly one common orbit in the sum. Its phase must therefore equal `H_uv`. In particular, every triangle wholly inside `N` has trivial gain around its cycle.

If `u,v` are nonadjacent in `N`, the real quotient says that there are exactly six common orbits, and (7) says that their six cube-root phases sum to zero. If their counts are `a,b,c`, then

\[
a+b\omega+c\omega^2=0
\]

forces `a=b=c`, because `1,omega` are linearly independent over the rationals. With total six, each phase occurs exactly twice.

This distinguishes phase assignments with identical real walk counts. For example, three of these paths cannot already have the same phase. It supplies information about a lift that the real equation, which merely counts the six paths, does not specify.

## 4. The real incidence structure when `N = K3,3`

Let the two parts be `U,V`, each of size three. The real block identity is

\[
MM^T=6J+6I-5N-N^2.
\]

For `K3,3`, its diagonal entries are nine, entries between distinct vertices in one part are three, and entries across the parts are one. Each row of `M` has size `12-3=9`.

Let `c_k` be its 27 column sizes. Then

\[
\sum_k c_k=54,
\qquad
\sum_k c_k^2=\mathbf1^TMM^T\mathbf1=108.
\]

Cauchy–Schwarz gives `sum c_k^2 >= 54^2/27=108`, with equality only when all column sizes are two. Thus each column is a pair of triangle vertices. The pair multiplicities are forced:

* Each of the nine pairs across `U,V` occurs once.
* Each of the six pairs within one part occurs three times.

This derives the required incidence structure directly, without an isomorphism census or an assertion of uniqueness from a program.

## 5. No proportional rows or columns in the gain matrix

Write

\[
G=\begin{pmatrix}0&Z\\Z^*&0\end{pmatrix},
\qquad Z\in\{1,\omega,\omega^2\}^{3\times3}.
\]

For distinct `u,u'` in `U`, equation (4) is

\[
\sum_{k:\{u,u'\}\subseteq\operatorname{supp}M_k}
Y_{uk}\overline{Y_{u'k}}
=-\sum_{v\in V}Z_{uv}\overline{Z_{u'v}}.
\tag{8}
\]

There are exactly three terms on each side. Let `(t_0,t_1,t_2)` be the phase counts in the three terms on the right before the minus sign. Moving them to the left gives six cube roots summing to zero. Thus the three incidence terms must have counts

\[
\boxed{(2-t_0,\;2-t_1,\;2-t_2).}
\tag{9}
\]

In particular, no `t_j` can be three. If two rows of `Z` were proportional, all three products in the right-hand sum would be the same cube root, which would force one incidence count to be negative. Therefore no two rows of `Z` are proportional.

Applying the same argument in `V`, using `Z^*Z`, proves the column version. We obtain

\[
\boxed{\text{No two rows and no two columns of }Z\text{ are proportional.}}
\tag{10}
\]

This forbids a balanced gain assignment on any of the `K2,3` or `K3,2` subgraphs determined by two triangle vertices in one part. In particular, it excludes the entirely balanced `K3,3` gain sector, in which switching would make all nine entries of `Z` equal to one.

For an across-part pair `u,v`, there is exactly one common incidence column. Since `G^2` has zero across-part block, (4) gives its ratio directly:

\[
Y_{uk}\overline{Y_{vk}}=Z_{uv}.
\tag{11}
\]

Thus `Z` determines all pairwise multisets of incidence ratios through (9) and (11).

## 6. Exact limitation: the triangle block still has solutions

Condition (10) is also sufficient for the triangle equation (4) with the forced real incidence support just described.

Indeed, every column of `M` contains only two points. Its ratio of the two nonzero cube-root entries of `Y` can therefore be chosen independently of the ratios in columns for other point pairs. For each across-part pair, prescribe its single ratio by (11). For each same-part pair, choose its three ratios with the counts in (9). These counts are nonnegative precisely because no two relevant rows or columns of `Z` are proportional. They sum to three. Choosing the first entry of each column as one and the second as the conjugate of its prescribed ratio realizes these prescriptions.

The diagonal entries of `YY^*` are automatically nine, since every row has nine unit entries. All off-diagonal entries now agree with (4) by construction. Thus the entire triangle principal equation is satisfied.

For a concrete symbolic example, take

\[
Z=\begin{pmatrix}
1&1&1\\
1&\omega&1\\
1&1&\omega
\end{pmatrix}.
\]

No pair of its rows or columns is proportional. The prescription above therefore gives a compatible `Y` for the triangle block. This example makes no claim about the existence of `F`, about the mixed equation (5), or about the bottom equation (6).

Accordingly, the gain restriction eliminates an actual class of possible lifts but does **not** exclude `N=K3,3` altogether. The open step is to combine these phase constraints with both remaining equations and the prescribed one-entry/two-entry pattern of `D`. Nothing in this note closes all of `t=6` or changes the global status of that branch.
