# Lean coverage: three skeleton obstructions

Date: 2026-09-08. Source:
[LOGIC-T6-SKELETON-OBSTRUCTIONS-2026-09-08.md](LOGIC-T6-SKELETON-OBSTRUCTIONS-2026-09-08.md).
Formal file: [FloodNewSkeleton.lean](../lean/FloodNewSkeleton.lean),
namespace `FloodNewSkeleton`, using `import Mathlib`.

The file is checked with Lean 4.32.2 via `lake env lean` in
`$MATHLIB_PROJECT`. No `sorry`, `admit`, new axiom, `decide`,
`native_decide`, or enumeration of graph configurations is used.
The three-value split in the union identity concerns the scalar
cardinality 0, 1, or 2, not a search through label assignments.

## 1. Finite incidence counting

| Source step | Formal theorem | What is proved |
|---|---|---|
| Sum point incidences over labels or points | `incidence_double_count` | Equality of actual Finset sums and filtered occurrence cardinalities. |
| Sum pair incidences over labels or pairs | `pair_incidence_double_count` | Uses the actual two-element powerset of the point set and the cardinality `choose(k,2)` of each label intersection. |
| Isolated point needs at least six triples | `isolated_point_capacity` | Starts with twelve labels, five other points each occurring six times, and intersection sizes at most three. The total thirty is derived by double counting. |
| Union formula for intersections of size at most two | `union_formula_at_most_two` | Counts the actual set of labels meeting W and proves its cardinality plus the pair-incidence sum equals the point-incidence sum. |

These are not certificates taking 30≤28 or 28≤27 as hypotheses.
The incidence sums leading to those contradictions are proved from
the finite families.

## 2. K2,3 plus an isolated point

* `mixed_bipartite_label_card_le_two` is a `SimpleGraph` theorem: a label satisfying the matching law and meeting both complete bipartite parts has at most two vertices.
* `k23_label_card_le_three` deduces the maximum label size from part sizes two and three.
* `k23_three_label_is_large_part` proves that a size-three label equals the large part.
* `k23_isolated_obstruction` combines these geometric statements with `isolated_point_capacity`. It chooses two distinct vertices in the three-point part, shows every large label belongs to their actual common-label set, and contradicts its cardinality bound four.

The last theorem explicitly takes the twelve labels through the isolated
point, the complete bipartite edges, the label matching law, the sixfold
point occurrences, and pair coverage at most four. It does not itself
derive those incidence hypotheses from the matrix identity of an SRG.
Within that boundary, the whole K2,3 capacity contradiction is proved.

## 3. A C4 component

* `k22_label_card_le_two` proves the size bound from the actual complete bipartite graph with two vertices in each part and the matching law.
* `c4_moment_obstruction` applies the finite union formula to point total forty and pair total twelve.
* `c4_incidence_obstruction` derives those label sums from individual point occurrence sets and the actual finite family of point pairs.
* `c4_component_obstruction` supplies the size bound from the graph geometry and combines the preceding results.

The remaining boundary is the specialization of the SRG incidence
identity to a C4 component: each of its points occurs ten times and
the six pair occurrence cardinalities sum to twelve. The final theorem
takes these counts as hypotheses. It does not model the other two
skeleton vertices or prove their lack of edges into this component.

## 4. C5 plus an isolated point

* `regular_two_cut_bound` double counts actual cut incidences in a two-regular finite graph, using an internal-degree bound.
* `c5_matching_label_card_le_three` applies that bound on five vertices: a matching label has at most three vertices.
* `c5_triple_contains_edge` proves that an independent triple would send six edges to a two-vertex complement of total degree four.
* `c5_edge_capacity_obstruction` bounds the large-label set by a finite union of the five edge fibres, each of cardinality at most one.
* `c5_isolated_obstruction` connects the two-regular graph geometry to that capacity argument and derives the contradiction.

The C5 theorem still takes an explicit five-element finite edge family
containing each graph edge in the five-vertex set. It does not construct
that edge family from a canonical C5 or derive its cardinality from the
degree sum. It also takes the SRG-derived point and edge coverages and
the matching law. Those are the remaining bridges, rather than missing
steps in the finite-union capacity calculation.

## 5. Source conclusions not covered

The following further conclusions of the source note are not formalized
in this module:

* The general induced-C4 formula involving the two outside neighbour counts, and the proof excluding three or four attachments from one outside vertex.
* The statement that a triangle dominates the other three skeleton vertices and every label meets it exactly once.
* The bound on the size of the unique label through a skeleton edge in terms of its endpoint degrees.
* The common SRG-to-skeleton construction, the matrix incidence identity, and the label matching theorem as applied to that construction.

The formalized obstruction theorems are conditional on these explicitly
stated incidence and matching inputs. This report does not claim an
end-to-end kernel proof starting from an actual SRG, a census of all
skeletons, or closure of t=6.
