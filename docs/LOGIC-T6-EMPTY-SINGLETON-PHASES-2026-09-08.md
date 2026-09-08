# Empty skeleton, three complete labels, and singleton double neighbours: phase constraints

Date: 2026-09-08. Method: exact cube-root identities and the local matching property. No enumerator, solver, phase scan, mathematical program, or Lean decision procedure was used.

**Proved here.** The remaining singleton-double configuration has two possible forms for the column sums of its four-by-four incidence matrix on O. In the form where all four columns are balanced, O cannot contain three points of one of the two parallel lines in the complete-column normal form.

**Not proved.** The entire singleton-double configuration, all configurations with three complete labels, N=0, or t=6 are impossible. The result below excludes a phase subcase; it does not complete the larger argument.

## 1. Previously proved support structure

Use the setup and conclusions of `LOGIC-T6-EMPTY-THREE-COMPLETE-CONTINUATION-2026-09-08.md`, Sections 5–7. There are three complete columns. One of them is u, whose double neighbours a,b have singleton labels {p},{q}. Put O=P minus {p,q}, so |O|=4.

The four single neighbours of u are Q_a,Q_b,Q_p,Q_q. Their labels restricted to O are its four distinct triples. Q_a and Q_b have no additional points; Q_p also contains p, and Q_q also contains q. The induced weighted graph on these six neighbours has precisely the weight-one edges

\[
Q_a-a-b-Q_b,\qquad Q_p-Q_q.
\tag{1}
\]

Every one of the other eighteen columns meets O in one or two points, and every pair of points in O occurs in exactly one of those eighteen columns.

The nontrivial-character equations, with F Hermitian, are

\[
YF=0,\qquad F^2+F=12I-Y^*Y,\qquad YY^*=12I.
\tag{2}
\]

Write omega for a primitive cube root of unity. The nonzero entries of Y are cube roots; F has positive cube roots at weight-one edges and negative cube roots at weight-two edges.

## 2. Normalization and the two columns on the path

Switch representatives so that

\[
Y_{r,u}=1\quad(r\in P),\qquad
F_{u,Q}=1\quad(Q\in\{Q_a,Q_b,Q_p,Q_q\}),\qquad
F_{u,a}=F_{u,b}=-1.
\tag{3}
\]

These switches are independent: N=0 allows independent fan-row switches, and each neighbour of u allows its own block switch.

Let W be Y restricted to the four rows O and four columns Q. The equation YF=0 at (r,u), for r in O, says that the three nonzero entries of each row of W sum to zero. Hence each row contains 0,1,omega,omega-squared, each once.

Every Q-neighbour vertex of a vertex z in u is a fan partner, since each singleton double neighbour uses exactly one fan partner and leaves one residual vertex. In the normalization (3), an entry Y_{r,Q}=1 means that the selected Q-vertex and selected fan vertex r are adjacent. Consequently each column of W contains exactly one entry 1. In particular, Q_p and Q_q obtain their fan partners in O, not at p or q: p and q are already partnered with a and b, respectively.

Put alpha=F_{a,Q_a}. By (1), the only nonzero term in (F²)_{u,Q_a} is −alpha. The (u,Q_a) equation in (2) gives

\[
\sum_{r\in O}Y_{r,Q_a}=\alpha-1.
\tag{4}
\]

There are three entries in this sum, exactly one of which is 1. If alpha=omega, the unique nonnegative cube-root counts summing to alpha−1 are (0,2,1); if alpha=omega-squared they are (0,1,2). Neither contains an entry 1. These count identities follow immediately by replacing omega-squared with −1−omega and comparing the integer coefficients of 1 and omega; no assignments are scanned.

Therefore alpha=1, and the Q_a-column of W is balanced: its three nonzero entries are 1,omega,omega-squared. The identical argument proves

\[
F_{a,Q_a}=F_{b,Q_b}=1,
\qquad
\sum_r W_{r,Q_a}=\sum_r W_{r,Q_b}=0.
\tag{5}
\]

## 3. The other two columns

Put beta=F_{a,b}. Applying (2) at (u,a) and (u,b), using (1), (3), and (5), gives

\[
Y_{p,a}=\overline\beta,\qquad Y_{q,b}=\beta.
\tag{6}
\]

Both entries are different from 1: each double neighbour must provide its one fan partner, whereas phase 1 in (3) would make the corresponding fan-to-double vertex the missing neighbour of u. Thus beta is a nontrivial cube root. Replacing the generator of the order-three action by its inverse if necessary, take beta=omega.

The (p,u) and (q,u) entries of YF=0 now give

\[
Y_{p,Q_p}=\omega^2,\qquad Y_{q,Q_q}=\omega.
\tag{7}
\]

Write theta=F_{Q_p,Q_q}. It is not 1: that phase would give a triangle through u using the two Q-vertices, in addition to the already forced residual triangle using a,b. The remaining equations at (u,Q_p) and (u,Q_q) give

\[
\sum_{r\in O}W_{r,Q_p}=-1-\overline\theta-\omega^2,
\qquad
\sum_{r\in O}W_{r,Q_q}=-1-\theta-\omega.
\tag{8}
\]

There are two possibilities for theta, described by a single scalar distinction:

* If theta=omega-squared, both sums in (8) are zero. All four columns of W are balanced.
* If theta=omega, the sums are 1+2omega and 1+2omega-squared. The nonzero entries in Q_p are therefore (1,omega,omega), and those in Q_q are (1,omega-squared,omega-squared).

Together with (5), this is the claimed restriction on the column sums. It is not itself a contradiction.

## 4. Exclusion when all four columns are balanced and O meets a line in three points

The three complete columns have the normal form proved in `LOGIC-T6-EMPTY-FULL-LABELS-2026-09-08.md`:

\[
(1,\omega^a,\omega^{c-a}),\qquad
a\in\mathbb F_3,\quad c\in\{0,1\}.
\tag{9}
\]

The two sets with c fixed will be called lines. The first column in (9) is u, as in normalization (3).

Suppose all four columns of W are balanced, and O contains three points r_1,r_2,r_3 of one line and one point s of the other line. Every row and every column of W sums to zero. Its rows have squared norm three.

For two distinct points r_i,r_j on the same line, their phase products in the three complete columns are 1,omega,omega-squared, once each. They share exactly two Q-columns and exactly one of the other eighteen columns. Orthogonality of these two full rows of Y requires the three remaining phase products also to be 1,omega,omega-squared, once each. In particular, the two Q-products are distinct.

Since every Q-column is balanced, its nonzero entries on two distinct rows are different. Hence each of the two Q-products is a nontrivial cube root. They must be omega and omega-squared. Thus

\[
\langle W_{r_i},W_{r_j}\rangle=-1
\qquad(i\ne j).
\tag{10}
\]

The column sums of W are zero, so

\[
W_s=-W_{r_1}-W_{r_2}-W_{r_3}.
\]

Using squared norm three and (10), for every i this yields

\[
\langle W_s,W_{r_i}\rangle=-(3-1-1)=-1.
\tag{11}
\]

Therefore the two Q-products for each cross-line pair (s,r_i) are again omega and omega-squared.

As r_i runs over the three points of its line, one of those cross-line pairs has a nontrivial cube root occurring twice among its three complete-column products. This follows directly from (9): when the first point is on c=0 and the second on c=1, write d for their a-coordinate difference. The products are

\[
1,\omega^d,\omega^{-d-1}.
\]

At d=1 they are (1,omega,omega). Reversing the order conjugates the products, with the same conclusion. That root has already used its maximum possible multiplicity two among the six common columns of the two Y-rows. Equation (11) adds it once more in Q, contradicting YY*=12I.

This proves:

\[
\boxed{\text{If all four Q-columns on O are balanced,
then O meets each line in exactly two points.}}
\tag{12}
\]

## 5. Remaining scope

The unbalanced alternative in Section 3 has not been excluded. Nor has the balanced alternative with two O-points on each line. The other eighteen incidence columns and their edges still have to satisfy the full equations (2), the real quotient equations, and every local matching constraint. This note gives no completed lift and no contradiction covering those remaining cases.

The normalization, the local matching interpretation, the conjugations,
and the balanced 3+1 contradiction were independently reconstructed and
checked by another AI agent and by the coordinating agent. This is a
mathematical audit, not Lean verification or external human peer review.
