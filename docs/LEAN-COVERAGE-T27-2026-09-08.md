# Lean coverage of the t = 27 pencil proof

Date: 2026-09-08.

The four new modules below formalize substantial parts of [LOGIC-T27-2026-09-07.md](LOGIC-T27-2026-09-07.md), whose written argument was reviewed in [AUDIT-T27-2026-09-08.md](AUDIT-T27-2026-09-08.md). **They do not yet constitute a Lean proof that a strongly regular graph cannot have the stated automorphism.** The unformalized interfaces are listed explicitly below.

All four modules import `Mathlib` directly and compile independently. They introduce no axioms and contain no `sorry`, `admit`, `decide`, `native_decide`, configuration enumeration, or solver certificates. Algebraic tactics such as `ring`, `linarith`, `nlinarith`, and `omega` construct proofs checked by Lean's kernel. Simplification of a displayed fixed matrix expands its entries; it does not search candidate graphs or phase assignments.

## 1. Files and verified statements

### `lean/FloodT27Arithmetic.lean` — namespace `FloodT27`

| Written source | Lean statement | Exact scope |
|---|---|---|
| Section 1, row entries | `triangle_row_binary`, `nontriangle_row_le_two` | Equality of integer first and second moments forces binary triangle-row entries; moments 14 and 18 force every nontriangle-row entry to be at most two. These hold for arbitrary finite row lengths. |
| Section 4, Cauchy inequalities | `finite_cauchy` | Proves Cauchy for every real vector indexed by `Fin n`. |
| Section 4, `q <= 3` | `decoration_edges_le_three` | Applies the proved inequalities to the actual 27- and 6-entry degree lists. Its inputs are the two degree sums and the second-moment identity (15); Cauchy is not assumed. |
| Section 4, equality at `q=3` | `equality_degree_lists` | From the exact sums, proves every `m_i=2` and every `a_u=1`, using vanishing sums of squared deviations. |
| Section 6, two-triangle row cap | `two_triangles_force_equality` | From `q<=3`, the total row sum, and `m_i<=2`, derives `q=3` and all `m_i=2`. |
| Section 2, ordinary line alternative | `ordinary_line_count_impossible` | Excludes the derived inequalities `8<=n` and `7n<=54`. The underlying graph-degree argument is not hidden in the theorem. |
| Section 2, petals | `petal_count_impossible` | From `n+s<=10`, `b+2s=27`, the petal-degree inequality and the simple-graph edge bound, derives the contradiction, including `s>=7`, `n<=3`, and `b>=9`. |
| Section 9, final row counts | `undecorated_cycle_has_zero_row` | The three exact counting identities force `n_0>=1`. |
| Section 5, norm arithmetic | `local_gram_norm_impossible` | The twelve binary inner-product coordinates cannot have the required norm two. |
| Section 5, finite-dimensional geometry | `local_orthonormal_frame_impossible` | In any real inner-product space of dimension at most eight, an orthonormal eight-frame spans the space. Lean constructs its orthonormal basis, applies Parseval, and derives the preceding norm contradiction. A coordinate expansion of the extra root is not assumed. The frame's construction from the paired graph roots remains to be supplied. |

### `lean/FloodT27Matrices.lean` — namespace `FloodT27Matrices`

| Written source | Lean statement | Exact scope |
|---|---|---|
| Section 1, equitable descent | `quotient_polynomial_descent` | Derives `B^2+B=12I+6J` from the SRG matrix polynomial, `XS=SB`, `LS=I`, and the three-element-orbit identity for `JS`. Construction of these matrices from a graph is separate. |
| Sections 2 and 5, Gram positivity/rank | `real_gram_posSemidef`, `eight_dimensional_gram_rank` | Proves positivity of real Gram matrices and rank at most eight for a factor with eight rows. It does not obtain that factor from CGSS. |
| Section 9, Gram kernel | `gram_kernel_iff`, `alternating_balance_from_gram` | Proves `M^T M z=0` implies `Mz=0`; the particular alternating vector and its annihilation must still be supplied. |
| Section 3, principal-block kernels | `psd_lower_block_kernel_iff`, `psd_lower_block` | Proves that a PSD lower-block kernel extends by zero to the full kernel, and conversely. Also proves positivity of the principal block. |
| Section 3, kernel-support identification | `psd_lower_kernel_equiv` | Explicitly constructs the linear equivalence between the lower-block kernel and the full kernel intersected with the subspace supported on the lower coordinates. This is a proved equivalence, not a dimension assumed equal. |
| Section 3, dimensions | `complementary_intersection_dimensions` | Derives the complementary-intersection dimension identity from Grassmann's formula and orthogonal complementation. |
| Section 3, rank transfer | `rank_transfer_of_kernel_equivalences` | Derives `rank H=3+rank K` when the two kernels are identified with complementary intersections in a 33-dimensional space, with subspace dimensions 24 and 27. The theorem concludes the rank identity; it does not assume it. The remaining interface is constructing its two equivalences from the quotient projectors. |
| Section 3, rank-eight consequence | `lower_block_rank_le_five` | Given the rank transfer and `rank H<=8`, derives `rank K<=5`. This short consequence is not presented as a proof of the transfer. |

### `lean/FloodT27PositiveBlocks.lean` — namespace `FloodT27PositiveBlocks`

`twoTrianglesK11` and `mixedMatchingK11` are the two displayed matrices **scaled by eleven**: they represent `11 K=11 D+44 I-6 J` in the labelings of Sections 6 and 8.

* `twoTriangles_positive_definite` proves strict positivity for the two-triangle cycle type plus its forced matching. The stronger bound `twoTriangles_lower` is `v^T(11K)v >= 11 ||v||^2`.
* `mixedMatching_positive_definite` proves strict positivity for the six-cycle with the forced mixed matching. The proved bound is `v^T(11K)v >= (11/8)||v||^2`.
* `mixedMatching_quadratic_identity` verifies the decomposition into symmetric and antisymmetric triples. `plusForm_lower` and `minusForm_lower` prove rational positive lower bounds; no numerical approximation to an eigenvalue or square root is used.

The matrices' positivity is unconditional. Showing that the appropriate branch of an arbitrary quotient is one of these matrices still requires the stated combinatorial relabeling arguments.

### `lean/FloodT27SamePart.lean` — namespace `FloodT27SamePart`

This formalizes the complete positivity step of Section 7, uniformly for **all six real same-part edge weights in `[0,1]` with positive total weight**. It is stronger than the required zero-one adjacency statement.

`samePartK11 w` is again `11 K`. For a vector `v`, let `d` be the six differences within its two triples, `p` the six corresponding sums, and `c` the three differences between the coordinates of its difference of triples. `samePart_sos` proves the exact identity

\[
v^T K v=
\frac16\sum d_i^2+
\frac{26}{33}\left(\sum v_i\right)^2+
\frac23\sum c_i^2+
\frac12\sum_i\bigl((1-w_i)d_i^2+w_i p_i^2\bigr).
\]

Every term is nonnegative for the stated weights. If equality holds, the within-part differences vanish and the total sum vanishes. Positive total edge weight then forces the remaining alternating coordinate to vanish. `samePart_positive_definite` concludes strict positive definiteness. Thus the analytic Laplacian step of the paper has an independently checked algebraic replacement, with no chord-layout cases.

## 2. What is still needed for the full graph theorem

The following are remaining formalization tasks, not axioms added to the modules.

1. **Construct the order-three orbit quotient.** Starting with the graph and automorphism, construct the 33 three-element orbits, their characteristic matrix and left inverse, prove equitability and symmetry, derive the row moments and exact counts of ones/twos, and produce the `27+6` block decomposition. The entry bounds follow from the proved row-moment lemmas. `quotient_polynomial_descent` handles the matrix polynomial once its objects and identities are available. A separate graph-adjacency SRG polynomial being developed elsewhere must be linked to this construction.

2. **Obtain rank eight from the classification.** Formalize the quotient spectrum `14^1,3^24,(-4)^8`, PSD/rank-nine statement for `3I-B+J`, connectedness and least-eigenvalue properties of the complement, and its use of the Cameron–Goethals–Seidel–Shult classification. A source search in the current Mathlib tree did not locate this classification. It has not been imported as a new axiom. The generalized-line graph representation, its incidence-rank lower bound, and the graph-degree bounds leading to the two proved numerical contradictions also remain to be supplied.

3. **Finish the quotient-projector rank transfer.** Construct the three-eigenspace projector and identify its kernel, the relevant coordinate subspaces, and their orthogonal complements. The PSD principal-kernel equivalence and the complementary dimension calculation are formalized; their complete specialization to `H` and `K`, including scale factors and the dimension 24 eigenspace, is not yet joined end to end.

4. **Derive the degree-list inputs from the block matrices.** Prove identities (14) and (15) for the constructed `M,D,A`. The Cauchy bound and its equality case are fully proved from those identities. Relating the resulting degree-one list to a perfect matching remains a graph step.

5. **Construct the local eight-frame.** From a zero row of `M`, derive the twelve-neighbor graph `6K2`; then construct the orthonormal frame from the twelve norm-two vectors and `r_v`. Its spanning property and the impossible extra root are now formalized once that frame is supplied.

6. **Finish the cycle-type reductions.** Prove that the weight-two graph on six vertices has cycle type `C6` or `2C3`. In the latter case, derive the row cap and label the matching. In the `C6`, `q=1,2` case, use the PSD alternating-vector equation to force all chords to be same-part. For `q=3`, prove the mixed-matching relabeling. The resulting positive matrices and the complete same-part family are already verified.

7. **Connect the undecorated-cycle counts.** Derive the circulant Gram entries, the alternating-vector annihilation, balanced row sizes, and the three counting identities (21)–(22). Gram-kernel transport and the final zero-row count are proved, but those concrete combinatorial identities have not yet been connected to the graph definitions.

These gaps include a substantial classical classification theorem and several construction/relabeling bridges. The existence of the compiled lemmas must not be reported as a completed Lean exclusion of `t=27`.

## 3. Verification environment

### Supplement added during the same formalization session

The common graph modules now prove the real quotient polynomial, its
row sums and symmetry from an actual SRG on explicit cyclic coordinates.
`FloodQuotientProjectors` additionally constructs the projectors onto
eigenvalues 3 and −4, proves their images equal the eigenspaces, and derives
dimensions 24 and 8 when the real quotient has trace 54.
`FloodGraphProjectors.ranks_t27` connects the projector ranks to that actual
SRG, assuming its cyclic-coordinate symmetry and the trace 54 condition.
Thus the quotient spectral multiplicities in items 2–3 above are no longer
entirely external. The orbit-type trace formula, full H/K projector
specialization, CGSS and the combinatorial constructions still remain.
See the [consolidated ledger](LEAN-COVERAGE-2026-09-08.md) for the final suite.

Compiler: Lean `4.32.2`, commit `f3b06c705e6c85f5314019d5d3baab0fec5b580c`, with the pinned Mathlib environment in `$MATHLIB_PROJECT`.

To reproduce the complete deductive suite, use the runner below:

```sh
# From the root of this repository, after preparing Mathlib as in README.md:
MATHLIB_PROJECT="$HOME/diehard99-mathlib" python3 scripts/check_lean_deductive.py
```

The source files are self-contained relative to Mathlib and do not import the older project modules or their proof assumptions.
