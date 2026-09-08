# t=6: the prism-minus-edge skeleton has only two incidence profiles

Date: 2026-09-08. This is a direct deduction from the incidence identity
and the label matching theorem. No enumerator, solver, phase scan, or
mathematical program was used.

**Scope.** For the skeleton specified below, every actual lift must use
one of two incidence profiles, up to reversing a path. This does not
exclude either profile or the skeleton. It is not a classification of
all t=6 skeletons.

## 1. Skeleton and labels

Let A,B,C form a triangle. Let a,b,c form the path a-b-c, and add exactly
the three edges A-a, B-b, C-c between these sets. Thus N is a triangular
prism with the edge a-c deleted. There are no other edges.

The 27 columns of M have labels S contained in these six points and obey

\[
MM^{\mathsf T}=6J+6I-5N-N^2.
\]

For a point v the occurrence count is 12-d_v; for distinct v,w the
pair count is 6-5N_{vw}-(N^2)_{vw}. Every label induces a graph of
maximum degree one in N, by the
[label matching theorem](LOGIC-T6-P3-CONTINUATION-2026-09-08.md).

Every edge of the triangle A,B,C has pair count zero. Its three points
each have degree three, hence each occurs nine times. Their total of
27 occurrences in 27 labels forces every label to contain exactly one
of A,B,C. No label can contain all of a,b,c, since they induce a
two-edge path. Thus every label has size one, two, or three.

The cross-pair counts, obtained by counting common neighbors in this
specified skeleton, are

\[
\begin{array}{c|ccc}
 &a&b&c\\\hline
A&1&4&5\\
B&4&1&4\\
C&5&4&1
\end{array}.
\tag{1}
\]

The pair counts of ab,bc,ac are respectively 1,1,5.

## 2. Only five types of triples can occur

A label containing ab must also contain one of A,B,C. The choices A
and B violate the matching theorem, since A-a-b and a-b-B are paths.
Consequently the unique such label is Cab. Likewise the unique label
containing bc is Abc.

The only other triples are Aac, Bac, Cac. Write their multiplicities
as alpha, beta, gamma. The ac pair count gives

\[
\alpha+\beta+\gamma=5.
\tag{2}
\]

This lists the possible triples by logical necessity; no list of
label assignments has been searched.

## 3. Every multiplicity is determined by these three integers

Subtract the triples from the pair counts (1), then use the nine
occurrences of each of A,B,C to recover its singleton count. The
result is the following full table; any label absent from it has
multiplicity zero.

| Label | Multiplicity | Label | Multiplicity | Label | Multiplicity |
|---|---:|---|---:|---|---:|
| A | alpha | B | beta | C | gamma |
| Aa | 1-alpha | Ba | 4-beta | Ca | 4-gamma |
| Ab | 3 | Bb | 1 | Cb | 3 |
| Ac | 4-alpha | Bc | 4-beta | Cc | 1-gamma |
| Aac | alpha | Bac | beta | Cac | gamma |
| Abc | 1 | — | — | Cab | 1 |

All multiplicities must be nonnegative integers. In particular,

\[
0\le\alpha\le1,\qquad 0\le\gamma\le1,
\qquad 0\le\beta\le4.
\]

Equation (2) implies alpha+gamma>=1. Therefore alpha+gamma is either
one or two. The reversal A↔C and a↔c is an automorphism of this
specified skeleton and interchanges alpha,gamma. Up to this reversal,
the two possibilities are exactly

\[
\boxed{(\alpha,\beta,\gamma)=(1,4,0)
\quad\hbox{or}\quad(1,3,1).}
\tag{3}
\]

Both give five singleton labels, fifteen two-point labels, and seven
three-point labels. These counts describe incidence columns with
multiplicity; they do not count possible weighted adjacency matrices
or phase assignments.

## 4. Remaining work

The derivation covers every actual lift with this particular skeleton.
It does not assume the completeness of the historical skeleton census.
The real bottom block D and the character phases Y,F remain to be
constructed or excluded for each profile in (3). No contradiction for
either profile is claimed here, and t=6 remains open.

An independent AI agent manually checked the nine cross-pair counts,
the three lower pair counts, all possible triples, every entry of the
multiplicity table, and the reduction (3). No correction was required.
This is a mathematical audit, not formal kernel verification or
external human peer review.
