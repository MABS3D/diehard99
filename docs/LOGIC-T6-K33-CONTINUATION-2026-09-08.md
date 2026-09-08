# Continuing the `K3,3` branch through the mixed and bottom equations

Date: 2026-09-08.

This note continues [LOGIC-T6-GAINS-2026-09-08.md](LOGIC-T6-GAINS-2026-09-08.md). It uses the mixed equation `YF=-GY` and the bottom equation `F^2+F=12I-Y^*Y`, rather than stopping at the triangle principal block.

**New necessary conditions:** the nontriangle character matrix `F` is invertible and has one of three explicitly determined characteristic polynomials. In two of the sectors, four or six pairs of proportional incidence columns impose a strict separation of their neighborhoods, including disjoint neighborhoods in the weight-two cycle graph. These are deductions without enumerating gain assignments. They do not yet contradict every sector, and this note does not claim to close `K3,3` or `t=6`.

## 1. Established setup

The six triangle orbits have skeleton `N=K3,3`, with parts `U,V`. The real incidence matrix `M` has 27 columns, all of size two. Each across-part pair occurs once, and each same-part pair occurs three times.

For a primitive cube root `omega`, write the nontrivial-character quotient as

\[
H=\begin{pmatrix}-I_6+G&Y\\Y^*&F\end{pmatrix},
\qquad
G=\begin{pmatrix}0&Z\\Z^*&0\end{pmatrix},
\qquad Z\in\{1,\omega,\omega^2\}^{3\times3}.
\]

The support of `Y` is `M`, and its nonzero entries are cube roots. The matrix `F` is Hermitian with zero diagonal. If the real nontriangle quotient is `D=2C+A`, then `F` has negative cube-root entries on the edges of `C`, positive cube-root entries on the edges of `A`, and zero elsewhere. The full character identity is equivalent to

\[
YY^*=12I+G-G^2,\tag{1}
\]
\[
YF=-GY,\tag{2}
\]
\[
F^2+F=12I-Y^*Y.\tag{3}
\]

The preceding note proved that no two rows and no two columns of `Z` are proportional. For a pair of its rows, if the three coordinatewise phase ratios have counts `(t_0,t_1,t_2)`, the corresponding three columns of `Y` have ratio counts `(2-t_0,2-t_1,2-t_2)`. There is a column version of the same statement.

## 2. A cube-root matrix lemma: `Z` is nonsingular

**Lemma.** A `3` by `3` matrix of cube roots with no proportional rows or columns is nonsingular.

Multiply rows and columns by cube roots so that its first row and first column are all one. Write the remaining square as

\[
Z=\begin{pmatrix}1&1&1\\1&a&b\\1&c&d\end{pmatrix}.
\]

Subtracting the first row from the other two shows that singularity would mean

\[
(a-1)(d-1)=(b-1)(c-1).\tag{4}
\]

Set `delta=omega-1` and `rho=1+omega=-omega^2`. Each quotient `(a-1)/delta`, and similarly the other three, belongs to `{0,1,rho}`. Denote them `a',b',c',d'`. The numbers `1,rho,rho^2` are distinct.

If the equal products `a'd'=b'c'` vanish, their zero factors force an entire row or column of the `2` by `2` difference matrix to vanish. For example, if `a'=0`, then either `b'=0` or `c'=0`. This would make a row or column of the original normalized `Z` equal to its first row or column, contrary to the hypothesis.

If the equal products are nonzero, all four entries are in `{1,rho}`. The common row ratio `a'/c'=b'/d'` is one, `rho`, or `rho^{-1}`. Ratio one makes the two original rows equal. Either other ratio forces each row of the difference square to be constant, making the two original columns equal. Both alternatives are forbidden. Thus (4) is impossible.

In particular, `Z` has three positive singular values `s_1,s_2,s_3`. Their squares sum to nine. None can equal three: that would consume the entire squared Frobenius norm and give rank one. Hence

\[
0<s_j<3\qquad(1\le j\le3).\tag{5}
\]

The eigenvalues of `G` are `+s_j,-s_j`. The polynomial `12+x-x^2` is positive on `(-3,3)`, so (1) is positive definite. Therefore

\[
\operatorname{rank}Y=6.\tag{6}
\]

## 3. The mixed and bottom equations force the spectrum of `F`

Taking adjoints of (2) gives

\[
FY^*=-Y^*G.
\]

Since `Y^*` is injective, this identifies the action of `F` on the six-dimensional space `image(Y^*)` with `-G`. Hermitian symmetry makes its orthogonal complement `ker Y` invariant as well.

On that 21-dimensional complement, (3) reduces to

\[
F^2+F=12I.
\]

Thus the eigenvalues there are three and minus four. The trace of `F` is zero, and the trace on `image(Y^*)` is `-trace G=0`. If their complementary multiplicities are `a,b`, then

\[
a+b=21,\qquad3a-4b=0,
\]

so `a=12,b=9`. Consequently

\[
\boxed{\operatorname{spec}(F)=\{3^{12},(-4)^9,+s_1,-s_1,+s_2,-s_2,+s_3,-s_3\}.}\tag{7}
\]

This proves that `F` is invertible, and exactly six of its eigenvalues lie strictly between minus three and three. It uses both remaining character equations, not just (1).

## 4. Only three spectral sectors remain

For two distinct rows of `Z`, nonproportionality means that their three phase ratios either contain each cube root once, giving inner product zero, or have multiplicities two, one, zero, giving squared inner-product modulus three. Let `r` be the number of orthogonal row pairs.

The Gram matrix `T=ZZ^*` has diagonal entries three. Therefore

\[
\operatorname{trace}T=9,
\qquad
\operatorname{trace}T^2=45-6r.
\]

It follows that

\[
\det(xI-G)=\det(x^2I-T)
=x^6-9x^4+(18+3r)x^2-\det T.\tag{8}
\]

The number of orthogonal column pairs is also `r`, because `trace((Z^*Z)^2)=trace(T^2)` and their nonzero off-diagonal squared moduli are also three.

Here is a short arithmetic restriction on `det T`. After normalizing the first row and subtracting it, the two other rows have every entry divisible by `pi=1-omega`. Thus `det Z` is divisible by `pi^2` in `Z[omega]`, and

\[
\det T=|\det Z|^2=9\,\operatorname{Norm}(\alpha)
\]

for a nonzero Eisenstein integer `alpha`. Hadamard's inequality gives `det T<=27`. The only possible positive norms up to three are one and three: the value two is impossible because

\[
\operatorname{Norm}(m+n\omega)=m^2-mn+n^2\equiv(m+n)^2\pmod3.
\]

Therefore

\[
\det T\in\{9,27\}.\tag{9}
\]

If at least one row pair is orthogonal, the product of the three off-diagonal Gram entries is zero. Expanding the determinant of this `3` by `3` Hermitian matrix then gives `det T=9r`. Hence `r=2` is impossible, `r=1` gives determinant nine, and `r=3` gives determinant 27. If `r=0`, determinant 27 would be equality in Hadamard's inequality and would force all row pairs orthogonal; thus its determinant is nine.

Combining (7)–(9), the following table is exhaustive by these inequalities and identities:

| `r` | `det(ZZ^*)` | Additional degree-six factor of `chi_F(x)` | `det F` |
|---|---:|---|---:|
| 0 | 9 | `x^6-9x^4+18x^2-9` | `2^18 3^14` |
| 1 | 9 | `(x^2-3)(x^4-6x^2+3)` | `2^18 3^14` |
| 3 | 27 | `(x^2-3)^3` | `2^18 3^15` |

In every row, the common factor of the characteristic polynomial is

\[
(x-3)^{12}(x+4)^9.
\]

This is a reduction of possible spectra, not an enumeration of matrices `Z` or `F`. Higher traces obtained from this table are consequences of the same spectral argument and must not be counted as independent exclusions.

## 5. How many incidence-column pairs are proportional?

Two columns of `Y` can be proportional only when they have the same two-point support.

For an orthogonal pair of rows of `Z`, the three coordinatewise ratios have counts `(1,1,1)`. Their three incidence-column ratios also have counts `(1,1,1)`, so none of those columns are proportional.

For a nonorthogonal row pair, the counts are a permutation of `(2,1,0)`. The complementary incidence counts are a permutation of `(0,1,2)`, giving exactly one proportional pair among those three columns. The same reasoning applies to column pairs of `Z`.

There are `3-r` nonorthogonal row pairs and `3-r` nonorthogonal column pairs. Thus the total number of proportional pairs of columns of `Y` is exactly

\[
\boxed{6-2r.}\tag{10}
\]

The three sectors therefore have six, four, and zero such pairs, respectively.

## 6. The bottom equation separates every proportional pair

Take a proportional pair of incidence columns `u,v`. Switching the initial vertex of one orbit allows the normalization

\[
Y_u^*Y_v=2.
\tag{11}
\]

Their real labels coincide and have size two. For the real bottom equation,

\[
(D^2)_{uv}+D_{uv}=6-M_u^TM_v=4.
\tag{12}
\]

For the character equation,

\[
(F^2)_{uv}=-2-F_{uv}.
\tag{13}
\]

These two identities already force relative gains on an edge between the pair. Put `d=D_uv` and `f=F_uv`. Let `T_0` count the common nontriangle neighbors of the two aligned vertices of these orbits. Fourier inversion of their three possible relative differences gives

\[
3T_0=(4-d)+2\operatorname{Re}(-2-f)
=-d-2\operatorname{Re}f.
\tag{14}
\]

Since `T_0` is nonnegative:

* If `d=1`, the gain `f=1` is impossible; its permitted values are `omega,omega^2`.
* If `d=2`, the gain is necessarily `f=-1`, so the missing matching is the aligned one.
* If `d=0`, equation (14) gives `T_0=0` directly.

In all permitted cases, `T_0=0`. This also has a direct graph interpretation: the aligned vertices already share the two triangle vertices prescribed by (11). They cannot be adjacent, and all their common neighbors have already been used. Their sets of nontriangle neighbors are disjoint.

It follows that, for every other nontriangle orbit `w`,

\[
D_{uw}+D_{vw}\le3.\tag{15}
\]

Indeed, two subsets of a three-vertex orbit with total size greater than three must intersect. In particular, `u` and `v` cannot both be joined by weight two to `w`. Thus

\[
\boxed{N_C(u)\cap N_C(v)=\varnothing.}\tag{16}
\]

So none of the six or four proportional pairs in the first two sectors can be a distance-two pair of the cycle graph `C`.

There are useful gain consequences at each other orbit as well. In the normalization (11), if `D_uw=2` and `D_vw=1`, the one-neighbor matching from `v` must be the missing matching from `u`; therefore

\[
F_{uw}=-F_{vw}.
\tag{17}
\]

If both real entries are one, their cube-root gains must differ, so that the selected neighbors are distinct. These restrictions apply separately at every `w`, not just after summing a trace or a class count.

As a purely matrix check of (16), a common `C` neighbor would contribute four to `(D^2)_uv`. Equation (12) would force `D_uv=0` and make this the only two-step contribution. The character value `(F^2)_uv` would then be a single unit, whereas (13) requires minus two. Its modulus is incompatible.

## 7. Remaining obstruction

The results above use the previously unexploited mixed and bottom equations. They force three possible spectra, an invertible nontriangle character matrix, exact numbers of proportional incidence-column pairs, and local phase and neighborhood separation around those pairs.

They do not yet exclude every compatible `C,A,F`. In particular, the `r=3` sector has no proportional incidence-column pairs, so the separation lemma alone says nothing about that sector. Even in the other two sectors, no contradiction was proved from the requirement that the specified pairs avoid common `C` neighbors and obey (17).

Accordingly, these are additional necessary conditions for a lift, not a completion of the `K3,3` branch. The missing step is still to prove that no zero-diagonal matrix with the required signed support can simultaneously realize (2), (3), and the real quotient equations. No program, finite assignment census, or historical solver verdict is used as a substitute for that step here.
