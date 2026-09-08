# The near-star singleton subsystem — entrywise-integrality blade
**Agent report, 2026-08-06. Pencil-only (per directive: no enumerations were run; all machine use = reading corpus files t6_cells.json / t6_lp_census.log / flood-spectrum.tex / STATUS).**

Verdict up front: **NO UNIFORM KILL at subsystem depth; reduced parameter space, stated exactly in §5; the obstruction the subsystem alone cannot see is identified in §6.** Three load-bearing corrections to the briefing are in §0.

---

## 0. Corrections to the briefing (each anchored on the corpus)

**(C1) The (2,2) identity is `D² + D = 12I + 6J − MᵀM`, not `16I`.**
Derivation: B² + B = 12I + 6J; block (2,2) of B² is MᵀM + D². Hence
`(D²+D)_uu = 18 − m_u` (m_u = |e_u|) — confirmed verbatim at flood-spectrum.tex:2433.
Off-diagonal `(D²+D)_uv = 6 − s_uv` is unaffected. *Negative control (near-miss log, §8): with the briefing's 16I the ledger below forces Σρ² = 86 − 2n₁ ≥ 76 against Σρ² ≤ 54 — "all 367 cells die in three lines". False: the census and cell 15's data refute it. The 4-unit diagonal error is exactly the gap.*

**(C2) Non-hub labels reach size 4.** The briefing's "sizes 1–3" is false for near-star cells: quad columns {x,ℓℓ′ℓ″} occur (cell 28 has three `[1,3,4,5]` columns; dead cells 29–31 likewise). All size-profile arithmetic below carries n₄.

**(C3) No block loops: D_uu = 0 for all 27 blocks** — Lemma "block diagonals vanish" (flood-spectrum.tex:2431 ff., Round 28). This kills loop-based internal configurations outright (see near-miss log: an all-loops matching witness I built died on this lemma).

---

## 1. The exact singleton subsystem (all constraints, with derivations)

Setting: points h (hub, adjacent to all), x,y (leaf edge), a,b,c (letters). H = the 7 hub columns; Sing ⊆ H the k pure-{h} singletons, k = 4/5/6 for hub partition type P1 (three pairs {h,ℓ}), P2 (triple {h,ℓ₁ℓ₂} + pair {h,ℓ₃}), P3 (quad {h,abc}). Non-hub columns: 20, each containing exactly one of x,y (since λ(h,x)=λ(h,y)=λ(x,y)=0, r_x=r_y=10); side X / side Y, 10 each; each letter in exactly 5 columns per side (λ(x,ℓ) = 6 − 0 − |{h}| = 5). m_j = |e_j|, f_j := 6 − m_j.

All laws below follow from the two entrywise readings
- (1,2): `w(u,p) := Σ_{j: p∈e_j} D_ju = 6 − 3[p∈e_u] − |e_u ∩ N(p)|` (kernel-held, FloodWLaw.lean),
- (2,2): `(D²+D)_uv = 6 − s_uv` (u≠v), `(D²+D)_uu = 18 − m_u`,
plus row sums `D𝟙 = 14𝟙 − Mᵀ𝟙`.

For u ∈ Sing (e_u = {h}, every non-hub point is a neighbour of h):

| # | law | value | derivation |
|---|-----|-------|-----------|
| L1 | row sum | (D𝟙)_u = 13 | 14 − 1 |
| L2 | hub-internal mass | Σ_{v∈H} D_uv = 3 | w(u,h) = 6 − 3 − 0 |
| L3 | point-class sums | w(u,p) = 5, all p ≠ h | 6 − 0 − |{h}∩N(p)| = 5 |
| L4 | pair demand, all hub pairs | (D²)_uv = 5 − D_uv | s_uv = 1 (any two hub columns meet exactly in h) |
| L5 | singleton × non-hub demand | (D²)_uj = 6 − D_uj, **every** non-hub j | s_uj = 0 — the singletons are the uniform s≡0 stratum |
| L6 | side split | Σ_{j∈X} D_uj = 5 = Σ_{j∈Y} D_uj | L3 at p = x and p = y (side X = the columns containing x) |
| L7 | outward mass eq | Σ_{j∉H} D_uj·m_j = 25 − β_u, β_u := Σ_{V∈H multi} D_uV(m_V − 1) | sum L3 over the five non-hub points; the letter classes double-count multi hub columns |
| L8 | 2-factor law (rederived) | Σ_j D_uj(D_uj−1) = 4: **exactly two entries = 2, no entry ≥ 3, rest 0/1** — for every one of the 27 block rows | (D²)_uu = 18 − m_u − D_uu = ΣD², row sum 14 − m_u, D_uu = 0 (C3) |
| L9 | column sums (zero-slack packing) | Σ_{u∈H} D_uj = f_j for j∉H; = ρ_j := 4 − m_j for j∈H | (1,2) at h, applied to column j; note Σ_{j∉H} f_j = 70 = 7·10 = Σ_{u∈H} (outward mass): **every** hub column has outward mass exactly 10, split 5/5 by side (w(V,x) = 6 − 0 − 1 = 5 for every hub column V) |

L8 matches the corpus's known "2-graph is 2-regular" law (STATUS, fine-engine section) — rederivation, not new; recorded as such per novelty audit. The quad (P3) is D-isolated in H (ρ = 0), so D_{u,Q} = 0; hence in P3, β_u = 0 and each singleton's letter classes are served entirely by non-hub columns: **each singleton's outward row covers each letter with total weight exactly 5** (and in P1/P2, 5 − D_{u,H(ℓ)}).

Structural repackaging: the outward data is a matrix **R ∈ {0,1,2}^{7×20}** (hub rows × non-hub columns; no 3s by L8) with
- row sums 10, split 5/5 by side (all seven rows);
- column sums exactly f_j (zero slack, L9);
- per-row count of 2-entries = 2 − (# internal 2s of that row) (L8 token budget);
- letter-class sums per row (L3/L7 analogues, incl. w(T,ℓ) = 2 for ℓ ∈ e_T, w(P,ℓ₃) = 2);
- prescribed off-diagonal Gram: `(R Rᵀ)_uv = 5 − D_uv − IP_hub(u,v)`, IP_hub(u,v) := Σ_{w∈H} D_uw D_wv (internal 2-path count, loop terms vanish by C3).

## 2. Ledger identities — every coarse aggregate closes with zero slack

Verified by hand three independent ways (this is the paper's "exhaustion principle" and its 515=515 remark, reproduced):
1. **Pair-demand aggregate.** Σ_{u<v∈H}(D²)_uv computed from L4 equals the same sum computed from L9 + Σρ² + the n-profile — identically (both give 96 + 0 after C3). No aggregate kill exists.
2. **X/Y transport.** Σ_{w} D_uw X_w = 55 (from summing L5 over j ∈ X) decomposes as 15 (hub, 5·3) + 40 (outward), and 40 = 3·5 + 5·5 identically once own-side/cross-side masses (3 incl. diagonal / 5, from w(j,x) = 3, w(j,y) = 5 for j ∈ X) are inserted. Zero content at this level.
3. **Per-column Sing aggregation of L5** closes identically given L9.

Consequence: any kill must be a **distribution/integrality** statement (per-pair, per-column, per-entry), never a sum. This sharply delimits where the blade can cut.

## 3. The forced size-profile family (one parameter per hub type)

With C(m,2)-coverage (non-hub pair coverage = 30 + 15/14/12 for P1/P2/P3) and Σm = 50 over 20 columns:
**(n₁,n₂,n₃,n₄) = (5−n₄, 3n₄, 15−3n₄, n₄)** for P1; **(4−n₄, 2+3n₄, 14−3n₄, n₄)** for P2; **(2−n₄, 6+3n₄, 12−3n₄, n₄)** for P3.
Per side: Σn = 10, sizes sum 25, letter slots n₂ + 2n₃ + 3n₄ = 15.
Anchors: cell 15 (P3): global (2,6,12,0), sides (2,1,7,0)+(0,5,5,0) ✓; cell 28 (P1): global (1,12,3,4) ✓; all 367 cells verified side-legal (letters 5/5/5 per side) by direct file reading.
*(Near-miss log: under the false size-≤3 assumption this family collapses to a unique point per type and a parity argument "kills" P1 entirely — refuted by cell 28's quads. Both the false kill and its refutation are recorded in §8.)*

## 4. Internal-graph casework (by hand; no loops, entries ≤ 2)

Internal masses ρ = 4 − m: singletons 3, pair-columns 2, triple 1, quad 0. Vertex options: ρ=3: {1,1,1} or {2,1}; ρ=2: {1,1} or {2}; ρ=1: {1}. Each 2-edge consumes one 2-token (L8) of each endpoint, leaving the row's outward 2-count at 2/1/0 accordingly. Global edge weight E_H = 9.

Demand transfer to the outward Gram: `(RRᵀ)_uv = 5 − D_uv − IP_hub(u,v) ≥ 0` — the nonnegativity check is never binding (IP_hub ≤ 4 in all cases), so **every** mass-legal internal graph is admissible at this depth; the internal freedom is genuine. Representative P3 transfers (Sing = 6 vertices, 3-regular weighted): K_{3,3}: overlaps 2 (co-side) / 4 (cross); prism: 3/4/3 (triangle edge / square edge / antipodal); three-2-edges + 1-matching: 5 − 2 − paths, etc. For P2, the triple's single internal unit and the pair's two units attach to singletons or each other — ≤ a dozen hand-cases; each yields an explicit Gram prescription for R. **No case dies internally; every kill burden lands on R and beyond.**

## 5. Verdict part 1 — the maximal forced structure (the reduced space, exact)

All 367 cells share, forced by pencil from the master identities:
1. the hub decomposition (7 columns, five partition types, k ∈ {4,5,6} singletons);
2. laws L1–L9, the R-matrix format of §1, and the zero-slack packings (col sums f_j exact, 70 = 7·10; sides 35 = 7·5);
3. the one-parameter size family of §3 per hub type;
4. the internal-graph case list of §4 with its exact Gram transfer;
5. the interlock law L5 in expanded form, for every u ∈ Sing, j ∉ H:
 `Σ_{w∈H} D_uw R_wj + Σ_{w′∉H} R_uw′ D_w′j = 6 − R_uj  (∈ {4,5,6})`,
 where the non-hub D-block carries: own-side mass 3 (incl. diagonal = 0 by C3), cross-side 5, hub-flow f_j, pair demands (D²+D)_jj′ = 6 − s_jj′, and its share of the 2-regular 2-graph.

The surviving freedom = (hub type, n₄, per-side letter designs within §3, internal graph of §4, R, non-hub D-block) subject to (1)–(5). Nothing smaller is derivable from subsystem-local laws: see §6.

## 6. Verdict part 2 — no uniform kill lives at subsystem depth; the obstruction

**Fact (from the corpus census, read-only).** The four dead near-star cells are 29, 30, 31, 87 — all hub type P2 — while 32 other P2 cells (42, 43, …) are LP-FEASIBLE, as are all censused P1 and P3 cells (incl. cell 15). Cells 29 and 42 have **identical hub type and hence the identical singleton subsystem** (every law in §1 is cell-independent given the hub type); they differ only in the non-hub design (29's X-side carries three quads {x,a,b,c} against 42's one). The class-level LP — which contains every linear aggregate of the subsystem laws — separates them.

**What this proves:** LP-level death is *not* decided by the subsystem; the deaths are design-dependent. **What it does not prove:** that no uniform *integer* kill exists (LP-feasible ≠ integer-feasible). Honest status of the integer question at each depth I reached by hand:
- entry level (L8), row level (L1–L3, L6, L7), pair level (L4 Gram transfer, §4), column level (L9): **all simultaneously satisfiable in the integers as far as pencil casework reaches** — every aggregate closes identically (§2) and every case in §4 produces a consistent Gram prescription with slack in R's design freedom. No contradiction is derivable at these depths.
- A uniform kill, if it exists, must therefore live in the **triple-and-deeper interlock (5) of §5** — the joint system (R, non-hub D-block) under L5 — which drags in the full non-hub side and is exactly the "fine near-star system, counts-as-variables" that STATUS queues as the next round. The singleton subsystem *alone cannot see it*: L5's left side is dominated by the non-hub D-block, which the subsystem treats as free.

**Verdict: REDUCED PARAMETER SPACE (§5), with a proven delimitation: no coarse/aggregate kill exists (§2, three closures), no internal-graph kill exists (§4), and LP death is non-uniform and design-dependent (this section). The recommended next blade application: the dead-quartet mechanism — all four deaths have quad-heavy X-sides (three, three, three, two quads); a hand Farkas extraction from cell 29's LP (14 classes) intersected with L5 is the highest-value authorized-run target.**

## 7. Finite cores (Boolean-exhaustible, for later Lean/authorized runs)

- **FC1 (internal graphs).** Loopless weighted graphs on 7 labelled vertices with masses (3,3,3,3,[3],·,·) per type, entries ≤ 2, edge weight 9: enumerable by hand or trivially by kernel; the case list of §4.
- **FC2 (outward existence, per cell, per internal graph).** ∃? R ∈ {0,1,2}^{7×20}: row sums 5/side; per-row 2-count = 2 − internal-2s; column sums 6 − m_j; letter-class row sums per L3/L7 (values 5, 5 − D_{u,H(ℓ)}, and 2 for the multi columns' own letters); off-diagonal Gram = 5 − D_uv − IP_hub. Bounded box, pure Boolean.
- **FC3 (interlock, per cell).** FC2 jointly with a symmetric non-hub D-block (20×20, zero diagonal, entries ≤ 2, own-side row mass 3, cross-side 5, 2-graph completion to global 2-regularity, (D²+D)_jj′ = 6 − s_jj′) satisfying L5 for all (u ∈ Sing, j ∉ H) — and its L5-analogues at T, P, Q with s_uj = |e_u∖{h} ∩ e_j|. This is the full-cell fine system; FC3 infeasibility for all designs in §3's family = the near-star closure.
- **FC0 (calibration negative control for any FC-runner).** Perturb any single constant (e.g. set a col sum to f_j + 1, or the Gram demand to 6): §2's closures fail by exactly the perturbation — an infeasibility the solver must detect, else the encoding is wrong.

## 8. Verification log (honest-verification doctrine)

Anchors (all against corpus data, no new computation):
- (D²+D)_uu = 18 − m_u: paper line 2433 ✓ (refutes briefing's 16I).
- D_uu = 0: paper Round-28 lemma ✓.
- Hub flow 6−m / 4−m, ledger Σ(4−|S|) = 18 = 2·9: FloodNearStar.lean (kernel) ✓.
- Side masses 3 (own) / 5 (cross) / 6−m (hub): match Round 36's ledger verbatim ✓; pair-demand aggregate closes as the paper's "515 = 515" ✓.
- Size-profile family §3: cell 15 = (2,6,12,0), sides (2,1,7,0)+(0,5,5,0) ✓✓; cell 28 = (1,12,3,4) ✓; all 367 cells side-legal (letters 5/5/5 both sides) ✓.
- 2-factor law: matches STATUS "2-graph is 2-regular" (known; rederived here from the diagonal identity in two lines).

Near-misses (recorded per doctrine — each caught by a corpus anchor before entering the report):
1. **The 16I catastrophe**: briefing's constant ⇒ Σρ² = 86 − 2n₁ ⇒ every near-star dead by a 3-line ledger. Refuted by cell 15's data and the census; the correct constant (12I) turns the same ledger into an identity. Moral: the ledger is exactly on the identity/contradiction knife edge — a 4-unit diagonal shift flips it.
2. **The size-≤3 parity kill of P1**: with the briefing's label sizes, per-side n₂ is forced odd while P1 needs global n₂ = 0 — "P1 dead by parity". Refuted by cell 28's quad columns. The parity argument survives only as: *in the n₄ = 0 stratum, P1 is empty* (true and possibly usable if n₄ can be bounded elsewhere).
3. **The all-loops OA witness**: matching-with-loops internal graph transfers overlaps (0 matched / 5 crossed) and reduces the P3 outward system to an orthogonal array OA(20,3,2,2) of index 5 — an elegant *integer* subsystem witness. Died on C3 (no loops). The loopless analogue (§4's three-2-edges + matching case) transfers overlaps (5 − 2 − paths) and remains a candidate witness family; its existence is part of FC2, not claimed.

Scripts: none created (pencil-only directive); machine use limited to reading/tabulating t6_cells.json, t6_lp_census.log, flood-spectrum.tex, STATUS.
