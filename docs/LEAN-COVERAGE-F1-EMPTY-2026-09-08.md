# Lean coverage: f=1 parity and empty-skeleton complete labels

Date: 2026-09-08. These files use `import Mathlib` and are checked with
Lean 4.32.2 in `$MATHLIB_PROJECT`, by `lake env lean` on each absolute file
path. They contain no `sorry`, `admit`, new axioms, `native_decide`, or
enumeration of graph/phase configurations. Logical case splits on a
single sign or cube-root value are scalar proof steps.

**Scope:** these are kernel proofs of the stated finite-set, graph,
matrix, and complex-number lemmas. They do not yet form an end-to-end
formalization starting from an actual SRG for every conclusion of the
source notes. In particular, neither t=6 nor f=1 is formally excluded.

## 1. f=1

Source: [LOGIC-F1-2026-09-07.md](LOGIC-F1-2026-09-07.md).
File: [FloodNewF1.lean](../lean/FloodNewF1.lean), namespace `FloodNewF1`.

| Step | Theorem | Formal boundary |
|---|---|---|
| Difference images are orthogonal | `quotient_difference_orthogonality` | Starts with the actual matrix equation for E,C, symmetry, Cy=0, zero sum of y, and the two stated bilinear vanishings. |
| A self-matched fibre contributes an even number to each normalized type | `paired_type_count` | Uses the actual product of a finite fibre set with Bool and equality of the two type values. |
| Each of four normalized sign types has cardinality three | `sign_type_card_three` | Starts with twelve actual columns, pointwise signs, and the three zero sums. Derives the filtered cardinality by summing the sign indicator polynomial. |
| At least four cross columns | `four_cross_columns` | Uses a finite type map, even self contributions, and the finite partition into its four fibres. |
| At least two cross fibres | `two_cross_fibres` | Combines the sign counts and type partition, with explicit even-contribution decomposition and two columns per cross fibre. |

Not yet formalized in this lane:

* The matched-fibre partition law from CE, the entry restrictions, and the matching involution.
* Constructing the difference vectors and proving their support, zero-sum, incidence-kernel, and bilinear-vanishing hypotheses from labelled fibres.
* Restriction to the twelve R-columns and normalization of the three sign rows.
* Connecting the resulting cross fibres to edges of the actual seven-point graph H.
* The explicit k8-5/k8-9 graph corollaries, the no-leaf argument, and the bipartite K2,5 classification.
* The spectral interval and final moment identities in the source note.

Thus `two_cross_fibres` is a substantial counting component of the
independent-triple theorem, not a declaration that the whole SRG-to-H
argument has already been kernel checked.

## 2. Empty skeleton and the three-complete-label continuation

Sources:
[LOGIC-T6-EMPTY-FULL-LABELS-2026-09-08.md](LOGIC-T6-EMPTY-FULL-LABELS-2026-09-08.md)
and [LOGIC-T6-EMPTY-THREE-COMPLETE-CONTINUATION-2026-09-08.md](LOGIC-T6-EMPTY-THREE-COMPLETE-CONTINUATION-2026-09-08.md).

File: [FloodNewEmpty.lean](../lean/FloodNewEmpty.lean), namespace `FloodNewEmpty`.

| Step | Theorem | Formal boundary |
|---|---|---|
| At most three complete labels | `complete_card_le_three` | Actual finite six-element supports, pairwise disjoint and avoiding the complete set inside a 27-element ambient set. |
| Quotient equation implies that support bound | `complete_bound_from_quotient` | Starts with nonnegative integer matrix entries, diagonal zero, symmetry, six-element positive supports, and the specialized zero quadratic demand between distinct complete columns. Disjointness and avoidance are proved. |
| Necessary Hall inequality | `local_partner_hall` | Starts with an actual injective assignment of fan vertices to an available finite set. It does not construct that assignment from the SRG neighbourhood. |
| Three-of-four implies two common columns | `two_common_of_three_in_four` | Actual filtered sets and the union/intersection cardinality identity. |
| O-sets intersect in at most one point | `omitted_intersection_from_point_counts` | Starts with disjoint Q-groups of size four, individual three-of-four incidences, and the remaining pair budget of three. The intermediate `pair_budget_obstruction` and `omitted_intersection_card_le_one` are also proved. |
| Two vertices of an independent orbit cannot fill the residual matching | `no_independent_residual_pair` | An actual `SimpleGraph`, a closed residual neighbour set of size two, and two nonadjacent members. |
| Eighteen outside columns meet O in one or two points | `singleton_outside_support_sizes` | Actual intersection cardinalities, eighteen columns, total incidence 24, and doubled pair count at most 12. The nonnegative integer defect is summed and forced to vanish. |
| Each of the four Q-intersections is a triple | `four_triple_supports` | Actual finite sets of size four, point counts three, pair counts two, and total incidence twelve. |

The reduction from the original graph to these local hypotheses is not
silently included. In particular, the actual partner injection, the
existence of the two residual vertices, and the MD-derived three-of-four
law still require bridges. The complete-column affine phase normal form
and the exclusion of a weight-two triangle through a complete orbit are
also not formalized here.

## 3. Singleton double neighbours and P4 disjoint union K2

File: [FloodNewEmptySingleton.lean](../lean/FloodNewEmptySingleton.lean),
namespace `FloodNewEmptySingleton`.

* `double_targets_distinct` proves that the two target Q-columns are distinct from their weight-two demands and row budgets.
* `four_column_support` treats the actual symmetric integer 4-by-4 Q-matrix. Its row equations, diagonal zero, label lower bound three, and label total fourteen force zero rows at the two double targets, the single weight-one edge between the other two columns, and sizes 3,3,4,4.

The theorem uses coordinates in which the distinct targets are indices
0 and 1. It does not itself construct the relabelling from the graph.
The graph-to-singleton reduction, the edge a-b of weight one, the unique
Q-neighbour of each double, and the assembly of the six-column
P4-disjoint-union-K2 statement remain separate bridges. The exact
support-matrix saturation is proved; a full lift exclusion is not.

## 4. Singleton phases

Source: [LOGIC-T6-EMPTY-SINGLETON-PHASES-2026-09-08.md](LOGIC-T6-EMPTY-SINGLETON-PHASES-2026-09-08.md).
File: [FloodNewEmptyPhases.lean](../lean/FloodNewEmptyPhases.lean),
namespace `FloodNewEmptyPhases`.

* `six_cube_multiplicities` proves the exact root counts from the quadratic equation of a nonreal cube root.
* `cube_filter_card_two` derives multiplicity two for each root on an actual six-element finite set with zero sum.
* `fourth_row_gram` proves the Complex Gram step from zero column sums, squared norm three, and the two inner products minus one.
* `no_double_root_cancellation` proves the final cube-root obstruction.
* `balanced_three_plus_one_impossible` combines the Gram step and the cross-pair orthogonality equation. Its contradiction is derived, rather than supplied as a forbidden-value hypothesis.

Still missing are the switches of orbit representatives, the equations
forcing the two path-edge phases, the two Q-column alternatives, the
complete-column affine normal form, and the geometric identification of
the same-line and cross-line products. The last theorem starts after
those product and Gram hypotheses have been established. It is not an
end-to-end formal exclusion of the balanced 3+1 lift subcase.

The older empty-skeleton note's affine normal form is recorded as
unformalized even though its later counting consequences are partly
covered. None of the open mathematical branches is labelled closed by
this coverage report.
