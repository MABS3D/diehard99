# Near-star cells, spectral/PSD blade — pencil-only session report

Date: 2026-08-06. Agent: near-star spectral lane (independent of the entrywise-integer sibling; no coordination, per brief).
Mode: **PENCIL ONLY** (mid-session directive: no enumerations, no numerical runs, no scripts). Every number below
was computed by hand in exact integer/rational arithmetic and cross-checked by at least one independent hand route
(see the verification log, §7). No process was touched; the LP census (t6_lp_census.log) was only read.

Objects and identities as in flood-spectrum.tex Rounds 33–37: quotient B = [[N+2I, M],[Mᵀ, D]],
B² + B − 12I = 6J; (1,1) MMᵀ = 6J + 6I − 5N − N²; (1,2) MD = 6J − 3M − NM; (2,2) D² + D = 6J + 12I − MᵀM;
M𝟙 = 12𝟙 − N𝟙, D𝟙 = 14𝟙 − Mᵀ𝟙. Near-star skeleton: hub h ~ {x,y,a,b,c}, leaf edge xy;
degrees (5,2,2,1,1,1). D is 27×27 symmetric, **zero diagonal** (t=6: the six triangle orbits are in the N-block),
entries {0,1,2}, row u: exactly two 2-entries and 10 − m_u ones (derived in §1.2 below from (2,2) diag).

---

## 0. Executive summary

1. **THE MAIN RESULT (new): the near-star flood-spectrum theorem.** The characteristic polynomial of D is
   **identical for every near-star cell** (all 367 enumerated cells, and any near-star cell whatsoever —
   it depends only on the skeleton):

       char(D) = (t − 3)¹² (t + 4)⁹ (t + 3)² (t + 2) · g₂(t),   g₂(t) = t³ − 8t² − 44t − 18  (irreducible /ℚ).

   This is the exact analog, for the hardest frontier skeleton, of the corpus's empty-skeleton flood
   spectrum theorem (NOTES-2026-08-05: 3¹², (−4)⁸, (−3)⁵, (11±√145)/2). The proof is pure pencil:
   the 6-dim row space V of M is D-invariant with **explicit integer action** Δ (no search, no choice),
   char(Δ) = (t+3)²(t+2)g₂(t); the complement V^⊥ carries D² + D = 12I, and tr D = 0 forces
   multiplicities (12, 9) uniquely. §1.
2. **Class-level corollary (the uniform spectral certificate, deliverable 3):** for any class structure
   refining labels, the transport matrix T decomposes as T̃ ≅ Δ ⊕ K with K a compression of
   3P₊ − 4P₋ (tr P₊ = 12, tr P₋ = 9): six eigenvalues of the class system are **forced exact
   cell-independent values**, all remaining eigenvalues lie in **[−4, 3]**, with rank rigidity
   (≥ ncl − 15 eigenvalues exactly +3; ≥ ncl − 18 exactly −4). This strictly sharpens cor:speccap on the
   fine subspace by a factor 4 (T ⪯ 3·diag(n) there, vs T ⪯ B ⇔ ≤ 12·diag(n)). §2.
3. **Ported teeth** (mechanisms already in the corpus for empty-N, now valid for near-star because only
   the forced spectrum was missing): 2-factor cycle count **r ≤ 8**; pair entanglement
   e_ij² ≥ (ℓᵢ+2eᵢ)(ℓⱼ+2eⱼ); even-cycle alternation; modular laws
   χ_A ≡ t¹³(t+1)¹⁴ (mod 2) ⇒ rank_{F₂}(A) ≥ 14, χ_{A−B} ≡ t¹⁵(t+1)⁹(t−1)³ (mod 3) ⇒ rank ≥ 12. §3.
4. **The three LP kills (cells 29, 30, 31)** are **one configuration** — the S₃-orbit of
   (hub partition (ab|c); x-side {∅, a², b², c², abc³}; y-side forced). I prove by hand that the y-side
   is the unique coverage-consistent completion, and that the five cells sharing this x-side are exactly
   {28, 35} (feasible, hub (a|b|c)) ∪ {29, 30, 31} (dead, hub (ab|c)): **the dead completions are exactly
   those whose y-side has neither a bare column nor a quad**. The kill is NOT reconstructible from any
   single aggregate: I verify by hand that every coarse invariant closes identically (515, 308,
   Σtₛ = 88, Σs² = 41 − 2τ — the closure theorem in action), and I localize the pressure point
   (the pure-{h} singleton column: moment floor 165 vs forced value 171–173, margin 6–8). The exact
   Farkas combination is left as a precisely-stated finite question (§4.5) with the extraction pattern
   already in the corpus (t6_farkas.py). §4.
5. **Point-induced cap on the singleton subsystem (deliverable/goal 3):** no forced negativity. Any
   contrast supported on the pure-{h} singletons lies in V^⊥, so the cap delivers the two-sided window
   fᵀDf ∈ [−4, 3]·|f|² (not negativity); the f=1 bipartite mechanism transplants as Lemma-7-type
   alternation rigidity. §5.
6. **Verdict (deliverable 5): no uniform kill from the spectral blade alone — and provably none is
   available at the coarse level** (witness: the forced spectrum *exists*; reality margin
   q(−1/4) = −225/64 ≠ 0; the trace equation 3n₊ = 4n₋, n₊+n₋ = 21 has the integral solution (12,9)).
   The blade's output is the uniform cage (§§1–3), which the z-LP does not contain (the LP has no PSD
   facts), plus two sharply-posed finite questions (§6) for the escalation phase. §8.

---

## 1. The near-star flood-spectrum theorem

### 1.1 Skeleton data (cell-independent)

Order the points (h, x, y, a, b, c). From MMᵀ = 6J + 6I − 5N − N² (hand expansion; N² diag = degrees,
off-diag = common neighbours):

    MMᵀ = [ 7  0  0  1  1  1
            0 10  0  5  5  5
            0  0 10  5  5  5
            1  5  5 11  5  5
            1  5  5  5 11  5
            1  5  5  5  5 11 ]

Row sums of M: r = (7, 10, 10, 11, 11, 11) (hub in 7 columns; x, y in 10; a, b, c in 11).
Coverages: λ(h,x) = λ(h,y) = λ(x,y) = 0, λ(h,·letters) = 1, all letter–letter and letter–x/y = 5 —
the Round 35/36 hub structure. Σ m_v = 60.

**Key uniform fact (U1).** Every column contains exactly one of {h, x, y} (hub columns contain h and no
x, y; non-hub columns exactly one of x, y — Round 36). Hence, writing χ_p ∈ ℝ²⁷ for the p-th row of M:

    χ_h + χ_x + χ_y = 𝟙₂₇ ,  equivalently  Mᵀw = 𝟙 for w = e_h + e_x + e_y .

Anchor: MMᵀ w = r must hold (count (column, its {h,x,y}-point) incidences): column p of MMᵀ summed over
h, x, y rows = (7, 10, 10, 11, 11, 11) = r ✓.

**(U2)** V := span{χ_h, …, χ_c} = row space of M has dim 6 (det MMᵀ = 10·6·6·390 ≠ 0, see 1.3),
and 𝟙 ∈ V by (U1). ker M = V^⊥ (dim 21).

### 1.2 Row structure of D (standard, re-derived)

(2,2) diagonal: (D²)_uu + D_uu = 6 + 12 − m_u; D_uu = 0 (t = 6: no triangle orbit outside the N-block), so
Σ_v D_uv² = 18 − m_u; with row sum Σ_v D_uv = 14 − m_u and entries {0,1,2}: #2-entries a satisfies
4a + (14 − m_u − 2a) = 18 − m_u ⇒ a = 2. Every row: two 2s, (10 − m_u) ones. D = A + 2B, B the
2-regular "2-factor" (loopless: zero diagonal), A the 0/1 remainder; #A-edges = (Σ(10 − m_u))/2 = 105.

### 1.3 The invariant subspace V and the explicit integer action Δ

From (1,2), for every point p: Dχ_p = 6·𝟙 − 3χ_p − Σ_q N_pq χ_q ∈ V. So **V is D-invariant** and, by
(U1), the action in the basis (χ_h, χ_x, χ_y, χ_a, χ_b, χ_c) is the integer matrix

    Δ = 6 w 𝟙₆ᵀ − 3I − N ,   w = (1,1,1,0,0,0)ᵀ:

    Δ = [  3  5  5  5  5  5      (row h)
           5  3  5  6  6  6      (row x)
           5  5  3  6  6  6      (row y)
          -1  0  0 -3  0  0      (row a)
          -1  0  0  0 -3  0      (row b)
          -1  0  0  0  0 -3 ]    (row c)

(Columns are images: Dχ_q = Σ_p Δ_pq χ_p.) **This matrix is completely forced — no choice, no case
analysis, no dependence on the hub partition or the side designs.**

Spectral decomposition of Δ by the S₃ × S₂ symmetry (S₃ on {a,b,c}, S₂ on {x,y}):

- e_x − e_y: Δ(e_x − e_y) = −2(e_x − e_y). **Eigenvalue −2, multiplicity 1.**
- e_a − e_b (and e_b − e_c): Δ(e_a − e_b) = −3(e_a − e_b). **Eigenvalue −3, multiplicity 2.**
- Symmetric part, basis u₁ = e_h, u₂ = e_x + e_y, u₃ = e_a + e_b + e_c:

      Δ₃ = [ 3 10 15
             5  8 18
            -1  0 -3 ]   (columns = images)

  char(Δ₃) = det(tI − Δ₃), expanded along the bottom row:
  = [180 + 15(t−8)] + (t+3)[(t−3)(t−8) − 50] = **t³ − 8t² − 44t − 18 =: g₂(t).**

So **char(Δ) = (t + 3)²(t + 2)·g₂(t)**, tr Δ = 0, and g₂ is irreducible over ℚ (rational roots must
divide 18; values at ±1, ±2, ±3, ±6, ±9, ±18 are −69, 17, −130, 30, −195, 15, −354, −258, −333, −999,
2430, −7650 — none zero) ✓.
Roots (isolated by integer evaluations): ν₁ ∈ (11, 12) since g₂(11) = −139 < 0 < 30 = g₂(12);
ν₂ ∈ (−3.4, −3.3); ν₃ ∈ (−0.5, −0.4). Πνᵢ = 18, Σνᵢ = 8, Σᵢ<ⱼνᵢνⱼ = −44.

### 1.4 The complement V^⊥ and the multiplicity forcing

C := D² + D = 6J + 12I − MᵀM. On V^⊥ = ker M (∌ 𝟙-component: 𝟙 ∈ V): Jv = 0 and MᵀMv = 0, so
**C|V^⊥ = 12·I** (multiplicity exactly 21: 12 is not an eigenvalue of C|V, see 1.5). D preserves V^⊥
(symmetry) and there satisfies D² + D = 12I ⇒ minimal polynomial | (t−3)(t+4): **eigenvalues 3 and −4
only.** Multiplicities: tr D = 0 and tr Δ = 0 give 3n₊ − 4n₋ = 0, n₊ + n₋ = 21 ⇒ **(n₊, n₋) = (12, 9)**,
unique in integers. This completes the theorem stated in §0.1.

Two remarks that make this formalization-ready in the FloodF1Base.lean pattern:
- Integer annihilating polynomial of D: (t−3)(t+4)(t+3)(t+2)·g₂(t), degree 7.
- Multiplicity forcing is two trace equations (tr D = 0, dim counts); all block data (Δ, N, MMᵀ, r) are
  explicit integer matrices; g₂'s coefficients come from a 3×3 determinant.

### 1.5 The C-spectrum (the "BASE diagonalization", deliverable 2)

Since T ⪯ BASE (cor:speccap) is the collapse of D ⪯ D² and BASE_full = P C Pᵀ, the universal
diagonalization object of the near-star family is **C itself**. By 1.3–1.4, C = Δ²+Δ on V, 12I on V^⊥:

    spec(C) = { 12^(21) } ∪ { 6^(2) } ∪ { 2^(1) } ∪ { γ₁, γ₂, γ₃ },   γᵢ = νᵢ² + νᵢ,

where the γᵢ are the roots of **q(t) = t³ − 160t² + 1198t + 306** (irreducible /ℚ; no rational root among
divisors of 306). Two independent hand derivations of q:
(a) direct 4-dim symmetric-block computation of C in the basis (χ_h, χ_x+χ_y, χ_a+χ_b+χ_c) using (U1):
    K₃ = 12I − A₃ˢ + 6 w̃ρᵀ with A₃ˢ = [[7,0,3],[0,10,15],[1,10,21]] (symmetric block of MMᵀ),
    w̃ = (1,1,0)ᵀ, ρ = (7,20,33); char(K₃) = t³ − 160t² + 1198t + 306;
(b) q = char(Δ₃² + Δ₃), verified at the determinant level: det Δ₃ = 18, det(Δ₃ + I) = −17,
    det(Δ₃² + Δ₃) = 18·(−17) = −306 = −q(0) ✓.
The isolated locations: γ₁ ∈ (152, 153), γ₂ ∈ (8, 9), and **γ₀ ∈ (−1/4, 0)** — indeed
q(−1/4) = −225/64 < 0 < 306 = q(0). This is the family's razor-thin reality margin: a single eigenvalue
of C below −1/4 would have killed all 367 cells at once (D² + D = C forces C ⪰ −¼I); the margin is
|γ₀ + ¼| ≈ 0.005. **Recorded as a near-miss.** Equivalently β = 1 + 4γ satisfies
β³ − 643β² + 20451β − 225 = 0 with Πβᵢ = 225 = 15² — the tell-tale square that makes the next step work.

**The two-cubic factorization (how the D-spectrum could have died and didn't).** Eigenvalues of D on the
γ-blocks satisfy μ² + μ = γᵢ, i.e. they are roots of q(t² + t), degree 6. For char(D) ∈ ℤ[t] the three
1-dim γ-eigenspaces must carry a Galois-stable set — a rational cubic factor of q(t²+t) picking one root
from each pair (partner cubics h(t) = −g(−1−t)). Hand factorization: writing g(t) = t³ + at² + bt + c,
m = a − 1, p = 1 − a + b, the resolvent conditions are
    2p = m² − m − 160,  c(p − c) = 306,  p² + c + pm − 2mc = 1198.
Scanning the divisor pairs of 306 = 2·3²·17 for p = c + 306/c ∈ {±307, ±155, ±105, ±57, ±43, ±35}:
641 + 8p must be an odd square; only p = −35 works (641 − 280 = 361 = 19²), giving m ∈ {10, −9} and then
c = −17, −18 respectively — both integral:

    q(t² + t) = g₁(t)·g₂(t),  g₁(t) = t³ + 11t² − 25t − 17,  g₂(t) = t³ − 8t² − 44t − 18,
    g₂(t) = −g₁(−1−t) ✓;  full expansion check: both sides equal
    t⁶ + 3t⁵ − 157t⁴ − 319t³ + 1038t² + 1198t + 306 ✓.

Had q(t²+t) been irreducible (or factored incompatibly), all 367 cells would have died on the spot —
this was the sharpest kill chance in the session and it **closes feasibly**: the explicit Δ (§1.3)
realizes the g₂ branch (char Δ₃ = g₂ — the branch is not chosen by Perron, it is *computed*). The g₁
branch is also excluded a posteriori by Perron (largest g₁-root ≈ 2.4 < 10 ≤ min row sum ≤ ρ(D)), a
consistent cross-check.

### 1.6 What the theorem gives against the f=1 calibration model

f=1 model (FloodF1Base.lean): BASE = 32I + 12A₁ + 16A₂ in J(7,2), = 312P₁ + 4P₆ + 24P₁₄; the 6-dim
component capped at 4 against scale 24. Near-star analog: the "small component where the cap bites" is
the **1-dimensional γ₀-component of C, of size |γ₀| < 1/4 against diagonal scale 12–17**: along its
direction f₀ (explicitly: f₀ = −(3+ν₃)χ_h − ((ν₃²+6)/10)(χ_x + χ_y) + (χ_a + χ_b + χ_c), ν₃ the small
g₂-root), Q ⪰ 0 forces fᵀTf ≤ ½γ₀|f|² < 0 — the transport matrix is *forced negative* along f₀ (the
forced-spectrum refinement pins it at exactly ν₃|f|²). **However** f₀ ∈ V, and every T-quadratic on V is
identity-forced by the coarse flow laws (§4.3) — the bite is absorbed identically, as thm:closure
predicts. The genuine room is on V^⊥ (§2).

---

## 2. The class-level uniform certificate: T̃ ≅ Δ ⊕ K

Fix any near-star cell and any class partition refining labels (ncl classes, sizes n_κ). Let
P (ncl × 27) collapse blocks to classes, T = P D Pᵀ (transport), B = P C Pᵀ (= BASE_full of the LP).
Let U = image Pᵀ (class-constant functions, dim ncl); V ⊆ U (labels are class-constant). Decompose
U = V ⊕ W, W := U ∩ V^⊥ = { f ∈ ℝ^ncl : Σ_{κ ∋ p} n_κ f_κ = 0 for all six points p }, dim W = ncl − 6
(the six point conditions are independent; their h+x+y sum gives Σ n_κf_κ = 0 for free, by (U1)).

Since V is D-invariant, the compression of D to U block-diagonalizes:

**Theorem (uniform near-star class certificate).**
Let T̃ = diag(n)^{-1/2} T diag(n)^{-1/2}. Then, in the splitting U = V ⊕ W:
1. T̃|V ≅ Δ exactly — six eigenvalues of the class transport are the **cell-independent** values
   {ν₁, ν₂, ν₃ (roots of g₂), −3, −3, −2};
2. T̃|W = K, a compression of D|V^⊥ = 3P₊ − 4P₋: **−4I ⪯ K ⪯ 3I**;
3. rank(3I − K) ≤ 9 and rank(K + 4I) ≤ 12: at least ncl − 15 eigenvalues of K equal 3 exactly, and at
   least ncl − 18 equal −4 exactly (bites for ncl ≥ 16, resp. ≥ 19; the census has cells up to ncl = 19);
4. eigenvalue equality in (3) forces genuine D-eigenvectors that are class-constant — rigidity to hand
   to the integer blade;
5. moment consequence, LP-expressible: Q̃|W = 12I − K **exactly** (C̃|W = 12I since ψ(W) ⊆ V^⊥), so for
   every f ∈ W, **9 Σ n_κf_κ² ≤ Σ_w (fᵀR_w)² ≤ 16 Σ n_κf_κ²** — spectrum of D²|V^⊥ = {9, 16} =
   {μ² : μ ∈ {3, −4}}. Both directions are new to the LP (it currently knows only Σ_w (fᵀR_w)² ≥ 0
   along such f).

Sharpness against cor:speccap: on W the cap says T ⪯ B i.e. T̃ ⪯ 12I; part (2) gives T̃ ⪯ 3I — a
factor-4 sharpening, the near-star instance of "the class collapse sees strictly more than the spectrum
alone" (Round 35), now with the *exact* constant.

All of §2 is cell-uniform: nothing except ncl varies. (For the killed cells 29–31: ncl = 14, so (3) is
silent there; the window (2)/(5) is not — see §6, finite question Q2.)

---

## 3. Ported teeth (empty-N mechanisms now valid for near-star)

The corpus's Round-3 blades (NOTES-2026-08-05, Lemmas 6–8, modular laws) require only: the forced
spectrum, D = A + 2B, and D ⪰ −4I / at most one eigenvalue > 3. All now hold for near-star. Ports,
each a one-line proof given §1 (novelty: the *statements for near-star* are new; the mechanisms are cited):

- **Cycle-count bound.** Compress D onto normalized 2-factor cycle indicators (r cycles, lengths ℓᵢ,
  internal chords eᵢ, cross A-edges e_ij): interlacing gives λ₁ ≤ ν₁, λ₂…λ_r ≤ 3, so
  4r + 2Σeᵢ/ℓᵢ ≤ ν₁ + 3(r−1), i.e. **r + 2Σ eᵢ/ℓᵢ ≤ ν₁ − 3 < 9** (g₂(12) = 30 > 0): **r ≤ 8** —
  every near-star 2-factor has at most 8 cycles (27 = Σℓᵢ, ℓᵢ ≥ 3). At r = 8 the parts lie in
  {3,4,5,6}, so each chord contributes ≥ 1/6 to Σeᵢ/ℓᵢ, while Σeᵢ/ℓᵢ ≤ (ν₁ − 11)/2 < 9/20 (rigorous:
  g₂(119/10) = 10679/1000 > 0 ⇒ ν₁ < 11.9); three chords would give ≥ 1/2 > 9/20 ⇒ **at r = 8, at most
  2 chords total**. (The empty-N analog at its tighter constant (5+√145)/2 allowed at most one chord;
  near-star's window is looser — do not overclaim.)
- **Pair entanglement.** E* := [zᵢᵀDzⱼ] − 3 diag(ℓᵢ) has at most one positive eigenvalue (Sylvester +
  interlacing at 3), diag entries ℓᵢ + 2eᵢ > 0 ⇒ every 2×2 principal minor ≤ 0:
  **e_ij² ≥ (ℓᵢ + 2eᵢ)(ℓⱼ + 2eⱼ) ≥ ℓᵢℓⱼ** — any two cycles of the near-star 2-factor are joined by at
  least √(ℓᵢℓⱼ) A-edges.
- **Even-cycle alternation (Lemma 7 port).** For an even cycle C with alternating z: zᵀ(D + 4I)z ≥ 0
  gives (chords at even distance) ≥ (chords at odd distance); equality ⇒ z is a (−4)-eigenvector ⇒
  Mz = 0 **and** Az = 0. (Mz = 0 is a real constraint here: alternating sums of the labels around any
  chordless even cycle must vanish in ℤ⁶ — a design identity connecting the 2-factor to the side designs.)
- **Modular laws.** χ_D mod 2 (D ≡ A): (t+1)¹²·t⁹·(t+1)²·t·t³ = **t¹³(t+1)¹⁴** ⇒ rank_{F₂}(A) ≥ 14
  (and even; A has 105 edges). χ_D mod 3 (D ≡ A − B): t¹²(t+1)⁹·t²·(t−1)·t(t−1)² = **t¹⁵(t+1)⁹(t−1)³**
  ⇒ rank_{F₃}(A − B) ≥ 12. Cheap per-candidate filters for the escalation phase.
- **Gram caging.** D + 4I ⪰ 0 with rank 18: the 27 blocks embed as norm²-4 vectors in ℝ¹⁸ with pairwise
  inner products D_uv ∈ {0,1,2}; dually 3I − D ⪰ 0 with rank 15: 27 pairwise non-acute norm²-3 vectors
  in ℝ¹⁵. (No contradiction by themselves; recorded as the geometric form of the cage.)

---

## 4. The three LP kills (cells 29, 30, 31)

Census state read from t6_lp_census.log (untouched, still running at cell 73 when read): near-star
verdicts so far: 15–28 and 32–73 LP-FEASIBLE; **29, 30, 31 DEAD(LP)** (≈40–52 s each — a deep simplex
infeasibility, not a presolve triviality like cells 5, 10).

### 4.1 The kills are ONE configuration (S₃-identification)

Reading t6_cells.json (canonical coordinates h=0, x=1, y=2, letters {3,4,5}):

- cell 29: hub {0}⁵, {0,3,4}, {0,5}; x-side {1}, {1,3}², {1,4}², {1,5}², {1,3,4,5}³;
  y-side {2,3}², {2,4}², {2,5}, {2,3,4}, {2,3,5}², {2,4,5}².
- cell 30: same with letter roles (3,4,5) → pair {3,5}, singleton 4; x-side identical.
- cell 31: pair {4,5}, singleton 3; x-side identical.

So 29/30/31 = the S₃-orbit of the single configuration
**hub partition (ab|c); x-side {∅, a², b², c², abc³}; y-side {a², b², c¹, ab¹, ac², bc²}** —
the census enumerates hub partitions in fixed coordinates, so one abstract cell appears three times, and
the LP verdict respects the symmetry (a strong external consistency check on the census: an equivariance
negative-control that passes).

### 4.2 The y-side is forced (hand lemma), and the five-cell family

Given hub (ab|c) and this x-side, coverage bookkeeping forces the y-side uniquely. Unknown y-side counts
(β bare, p_a p_b p_c pairs, t_ab t_ac t_bc triples, q quads); the x-side quads give every pair 3, the hub
column ab gives 1: t_ab + q = 1, t_ac + q = t_bc + q = 2; letter counts 5 give p_a = p_b = 2 + q,
p_c = 1 + q; the column count 10 then gives β + q = 0 ⇒ **β = q = 0** and the stated y-side. Same
bookkeeping for the other hub choices over the same x-side: hub (a|b|c) gives β + q = 1: two completions —
(β,q) = (1,0) = **cell 35**, (0,1) = **cell 28** — both LP-FEASIBLE; hub (abc) gives β + q = −2:
impossible (no such cell exists ✓). So the full family over this x-side is {28, 35, 29, 30, 31} and
**the dead members are exactly the completions whose y-side has neither a bare column nor a quad** —
the two "extreme" classes both missing on the y-side while the x-side has a bare and a triple quad.

### 4.3 Which laws bite — what can be said honestly by pencil

The z-LP (t6_cell_lp.py, read in full) is: z ≥ 0 over (class, struct-pair, profile) options from the
local polytopes (A); equalities: sizes, means (D), transport symmetry (B), struct budgets (2n_κ
endpoints, symmetric), and the moment law (C) with T substituted (Q_λκ + T_λκ = B_λκ entrywise — note
the code's doubled off-diagonal convention). By thm:closure, no single trace/counting aggregate can be
the mechanism, and I verified this concretely by hand on this cell — every coarse quantity I assembled
**closes identically** (negative controls, all ✓):

- side-coarse second moment: Σ_w (x-weight)² = 10·9 + 10·25 + 7·25 = **515 = 515** (reproduces the
  Round 36 number independently);
- hub-set second moment: Σ_w (hub-weight)² = 308 = B-total 326 minus hub-internal T-total 18 ✓;
- with s_w := R_w[H2] + R_w[H3] (weight into the two decorated hub columns; t_w := hub-weight of w):
  Q-rows force Σ_w t_w s_w = 88 and Σ_w s_w² = 41 − 2τ (τ := D(v_{H2}, v_{H3}) = T_{H2,H3} ∈ {0,1}),
  and both are *identities* of the hub subsystem (Σs² decomposes as 16 + 2(5−τ) + 15 via the forced
  single-column moments below) — zero teeth, exactly as the exhaustion principle predicts.

What the class system **does** pin by hand (used above, worth recording):
- every n = 1 class κ has forced single-column moments: Σ_w R_w[κ] = 14 − m, Σ_w R_w[κ]² = 18 − m
  ⇒ the column pattern is exactly {2, 2, 1^(10−m)} — the class level re-derives the row structure of
  §1.2 (consistency);
- hub flows: T(hub-set, κ) = (6 − m_κ)n_κ for every non-hub κ; hub-internal T-total 18, split
  15/2/1 across H0/H2/H3 rows with the single coupling parameter τ; T_{H0,H0} = 12 + 2τ;
- quad rigidity (fine, this cell): for each of the three x-quads,
  2R[XQ] = 1 + R[X0] − R[H2] − 2R[H3] − (R[Yab] + R[Yac] + R[Ybc]) ⇒ **R_w[XQ] ≤ 1** per quad block and
  T_{XQ,XQ} ∈ {0, 2} — the three quads carry at most one internal D-edge;
- pressure-point ledger: for the pure-singleton column H0 (n₀ = 5): forced Σ_w R_w[H0] = 65,
  Σ_w R_w[H0]² = 173 − 2τ ∈ {171, 173}; the per-block caps (3/2/1 on hub blocks, 6 − m on non-hub)
  admit a spread with Σ R² = **165** — margin 6–8. Every sharpening I attempted (the s-coupling, the
  t-weighted mean) closes identically instead of raising the floor. The kill therefore lives strictly
  in the **joint side×side / hub×side moment rows** — a genuinely multi-row Farkas combination, which is
  consistent with the ~50 s simplex time and with the closure theorem (the certificate must aggregate
  Hadamard-stratified rows, not counting rows).

### 4.4 Interpretation

The killed configuration maximizes concentration: the x-side puts all pair-coverage into three identical
quads plus a bare column (forcing, per §4.2, a y-side with no extreme columns), and the hub decoration
(ab|c) aligns with the x-quads' letters. The singleton subsystem (the declared Round-35 target) is
where the numeric pressure shows (margin 6–8 over 27 blocks). The LP's Farkas certificate will be a
rational combination concentrated on: the H0/H2/H3 columns' moment rows, the x-side internal rows
(X0, XQ), and the transport-symmetry rows linking them — this is a *prediction* (falsifiable by the
extraction in §6/Q1), not a claim.

### 4.5 What was NOT done (honesty)

A complete hand Farkas certificate for a 14-class LP (≳5000 options, 105 moment rows) was not
reconstructed, and rerunning the LP for duals was barred by the pencil-only directive. The precise
finite question is recorded in §6/Q1 with the corpus-standard extraction pattern (t6_farkas.py:
auxiliary LP for y, then exact Fraction verification — the near-star version needs only the constraint
matrix of t6_cell_lp.py's build_lp, already read).

---

## 5. The point-induced cap on the singleton subsystem (goal 3)

Round 35's point-induced cap (paper: FᵀAF ≤ 2fᵀL_H f, shape Laplacian; bipartite cross-components force
A ⪯ 0 along the direction, re-deriving the even-cycle law) is stated for the f=1 doubled-K₇ cell. The
near-star transplant, tested as instructed on the singleton subsystem: any f supported on the pure-{h}
singleton class with Σf = 0 has Mf = 0 (all these columns share the label {h}), hence f ∈ V^⊥, where §1
gives the **two-sided window** −4|f|² ≤ fᵀDf ≤ 3|f|², i.e. fᵀA f ≥ −4|f|² − 2fᵀBf. **No forced
negativity of A arises** — the RHS-vanishing mechanism of the f=1 case (a bipartite component of the
cross-edge graph) has as its near-star analog the equality case of Lemma 7 (§3): alternating vectors on
chordless even B-cycles inside the class are exact (−4)-eigenvectors, forcing Az = 0 and the label
identity Mz = 0 — rigidity, not negativity. More generally every class-internal contrast (any f with
label-constant support and zero sums) lies in V^⊥ and obeys the same window; this is exactly the K-block
of §2. Conclusion: on the singleton subsystem the cap **cannot force negativity** (witness: the window
is achieved by the forced spectrum itself); its correct use is the [−4, 3] window plus the equality
rigidity.

---

## 6. Finite questions left for an authorized run (precisely stated)

**Q1 (Farkas extraction for the killed cell).** For cell 29 (equivalently 30/31): build A, b as in
t6_cell_lp.py build_lp; solve max{yᵀb : Aᵀy ≤ 0} (or the bounded variant of t6_farkas.py find_y);
verify yᵀb > 0 in exact rationals; report the support of y grouped by row type
(sizes/means/transport/struct/moments) and, within moments, by (λ,κ) block. Expected (per §4.4): moment
rows on {H0, H2, H3} × {X0, XQ, y-triples} plus transport rows. This turns the one LP kill into a
pencil-checkable proof object and, if the support is small, a generalizable mechanism.

**Q2 (does the uniform certificate bite?).** For each LP-FEASIBLE near-star cell, add to the z-LP the
§2(5) window rows for a basis of W (both directions), plus — as an SDP if wanted — the full
T̃ ≅ Δ ⊕ K structure with rank caps (3). Any cell whose LP polytope violates them dies with a mixed
LP/PSD certificate. This is the class-level payload of the forced spectrum; it is strictly outside the
current LP (which contains no PSD facts). Cheap first probe: ncl ≥ 16 cells, where the forced
+3-eigenvalue multiplicity (part 3) is nonvacuous.

**Q3 (2-factor census).** Enumerate partitions of 27 into r ≤ 8 parts ≥ 3 (there are few) and apply the
entanglement/isoperimetric inequalities of §3 with the near-star constants to cage admissible cycle
types per cell family — the empty-N Round-3 collapse (191 → 2 types) suggests a near-star analog is
within reach once row-sum μ-accounting is set up per label multiset.

---

## 7. Verification log (hand anchors; every line checked this session)

1. MMᵀ entries vs coverage facts (λ(h,x) = 0 etc.) — matches Round 35/36 structure ✓.
2. MMᵀw = r (the (U1) incidence identity) ✓.
3. spec(MMᵀ) = {10, 6, 6} ∪ roots(t³ − 38t² + 274t − 390): trace 38 ✓, Σ(2×2 minors) 274 ✓, det 390 ✓;
   total trace 60 = Σ(12 − deg) ✓.
4. Δ: e_x − e_y ↦ −2, e_a − e_b ↦ −3 (explicit column arithmetic) ✓; tr Δ = 0 ✓; char Δ₃ = g₂ by
   bottom-row expansion ✓; tr Δ² = 174 two ways (matrix entries: 54 + 50 + 50 − 30 + 50; spectral:
   9 + 9 + 4 + 152 with p₂(g₂) = 8² + 2·44 = 152) ✓.
5. q(t): char(K₃) with trace 160 ✓, Σ minors 1198 ✓, det −306 by two expansions ✓; and independently
   det(Δ₃² + Δ₃) = 18·(−17) = −306 ✓. γ-locations by sign changes: q(0) = 306, q(−1/4) = −225/64,
   q(8) = 162, q(9) = −1143, q(152) = −2430 < 0 < 19737 = q(153) ✓.
6. Global traces: tr C = 486 − 60 = 426 = 12·21 + 174 ✓ (= tr D², i.e. Σ(18 − m) ✓).
   tr D = 0 ✓ (multiplicity forcing (12,9): 3·12 = 4·9 ✓).
   tr D² = 9·12 + 16·9 + 9 + 9 + 4 + 152 = 426 ✓.
   **tr D³ two fully independent ways: spectral 27·12 − 64·9 − 27·2 − 8 + p₃(g₂ = 1622) = 1308; identity
   route tr D³ = tr(CD) − tr D² = [6·318 − tr(MDMᵀ)] − 426 = 1908 − 174 − 426 = 1308** ✓ — where
   tr(MDMᵀ) = 6Σr − 3 tr MMᵀ − tr(N MMᵀ) = 360 − 180 − 6 uses Σ_edges 2λ = 6 ✓.
7. Factorization: q(t²+t) = g₁g₂ verified by full polynomial expansion (all seven coefficients) ✓;
   g₂(t) = −g₁(−1−t) ✓; irreducibility of q, g₁, g₂ by rational-root exhaustion ✓.
8. β-cubic (β = 1 + 4γ): Σβ = 3 + 4·160 = 643 ✓; Σ_{i<j}βᵢβⱼ = 3 + 8·160 + 16·1198 = 20451 ✓;
   Πβ = (−4)³·q(−1/4)·(−1)³ = 64·(225/64) = 225 ✓.
9. Class-level identities on cell 29 (all close, §4.3): 515 ✓, 308 = 326 − 18 ✓, singleton columns
   {2,2,1^(10−m)} ✓ (α = 2 from 4α + β = 18 − m, 2α + β = 14 − m), Σt_ws_w = 88 ✓, Σs² = 41 − 2τ ✓.
10. Cell-family bookkeeping (§4.2): all coverage/letter/column counts of cells 28, 29, 30, 31, 35
    re-derived and matched against t6_cells.json ✓; hub (abc) impossibility (β + q = −2) consistent with
    census absence ✓.
11. Calibration against the corpus model: the empty-N flood theorem's chain (R-block → forced spectrum →
    trace forcing → identity closure of tr D^k) reproduces step-for-step in the near-star setting with
    R = span{𝟙, m} replaced by V = rowspace(M); their "no eigenvalue 2 / tr-stack closes identically"
    phenomena recur here (eigenvalue 1 absent; §4.3 closures) ✓.

Numerical approximations appearing above (ν₁ ≈ 11.84 etc.) are decorative only; every load-bearing claim
is an integer/rational identity or a sign of an integer polynomial at an integer/rational point.

## 8. Novelty audit (grep-verified against the corpus before writing)

- Empty-N forced D-spectrum: EXISTS (NOTES-2026-08-05 "FLOOD SPECTRUM THEOREM", t6_flood_theorem.py;
  paper Outlook: "should repeat for every sparse skeleton; the single-edge case is next").
  **Near-star instance: NOT in corpus** (no hit for the g₂/q coefficients anywhere; STATUS lists
  "implement the eigen-…" as NEXT for near-star; t6_dspec.py targets the old t6_candidates.json and is
  numerical, reality+trace-existence only — no factorization, no explicit Δ, no uniqueness).
- Δ-mechanism via (1,2) MD-identity on rowspace(M) with 𝟙 ∈ V: not in corpus (empty-N used the 2-dim
  span{𝟙, m}; the 6-dim V and (U1) are new).
- Class-level Δ ⊕ K decomposition and the [−4,3]/rank-rigidity certificate: not in corpus.
- Entanglement/alternation/modular mechanisms: IN CORPUS for empty-N (Lemmas 6–8, modular laws);
  §3 states their near-star instances (new statements, cited mechanisms).
- S₃-identification of the three LP kills and the forced-y-side five-cell family: not in corpus
  (census log lists verdicts only).
- 515 closure: in corpus (Round 36) — reproduced here as a control, not claimed.

## 9. Verdict

**No uniform kill.** The spectral blade cannot kill the near-star family at the coarse level, and this
is now *proved*, with the witness in hand: the forced spectrum exists (reality clears −1/4 by the exact
margin q(−1/4) = −225/64; the rational two-cubic factorization exists; the trace equations have the
unique integral solution (12, 9)); moreover every V-direction bite is identity-absorbed (§1.6, §4.3).
**What the blade delivers instead** is the strongest uniform structure so far on this frontier: one
cell-independent characteristic polynomial for all 367 cells, an explicit forced 6-dim integer action Δ,
a class-level certificate (Δ ⊕ K, window [−4,3], rank rigidity) strictly beyond the z-LP, and the ported
cage (r ≤ 8, entanglement, modular ranks). The three LP kills stand as census facts, structurally
identified as one S₃-orbit with a fully forced completion; their Farkas anatomy is Q1, the certificate's
bite on the survivors is Q2. Formalization target (FloodF1Base pattern): Δ, char Δ = (t+3)²(t+2)g₂,
q(t²+t) = g₁g₂, multiplicity forcing — all integer, kernel-sized.
