/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodSignCounting.lean — Rounds 10d–10f support (f = 1 involution
campaign): the sign and counting laws of the per-edge triangle census,
the opposite-unit chase, the covering regroup behind the
unbalanced-fibre theorem, the star cycle law, and the star sieve
(no-leaf, forced-degree bound, slack sum).  Kernel-verified; no sorry;
standard axioms only.

Axiomatization convention (as in FloodA21.lean / FloodPairFloors.lean):
each law is stated over abstract finite types, with the structural
facts established by the hand derivations of flood-spectrum.tex
(§Round 10d, §Round 10f) supplied as hypotheses.  Verified here is the
DERIVATION — the arithmetic, sign algebra, and counting steps — not
the graph-theoretic modelling that produces the hypotheses.
-/

import Mathlib

open Finset

namespace FloodSignCounting

/-! ### Round 10d: per-edge plain-triangle counts (Lemma pertau)

Law (i) of Round 10 gives, on a weight-1 edge {u,v},
walkSum = 3 − 2·Fcommon − (δ_u + δ_v); splitting the walk sum at the
two weight-2 partners gives walkSum = τ + 2m.  The parity of τ is
therefore governed by δ_u + δ_v alone — the parity mechanism that
turns the two-sided evaluation into the unbalanced-fibre theorem
instead of an outright clash. -/

/-- General-f parity mechanism: τ ≡ 1 + δ_u + δ_v (mod 2). -/
theorem tau_parity (walkSum Fcommon du dv τ m : ℤ)
    (hwalk : walkSum = 3 - 2 * Fcommon - (du + dv))
    (hsplit : walkSum = τ + 2 * m) :
    τ % 2 = (1 + du + dv) % 2 := by omega

/-- Interior edge (f = 1): both ends plain, no common fixed
neighbour — τ = 3 − 2m, odd. -/
theorem tau_interior (walkSum Fcommon du dv τ m : ℤ)
    (hwalk : walkSum = 3 - 2 * Fcommon - (du + dv))
    (hsplit : walkSum = τ + 2 * m)
    (hF : Fcommon = 0) (hu : du = 0) (hv : dv = 0) :
    τ = 3 - 2 * m := by omega

/-- Special edge (f = 1): exactly one cross-edged end — τ = 2 − 2m,
even. -/
theorem tau_special (walkSum Fcommon du dv τ m : ℤ)
    (hwalk : walkSum = 3 - 2 * Fcommon - (du + dv))
    (hsplit : walkSum = τ + 2 * m)
    (hF : Fcommon = 0) (hu : du = 1) (hv : dv = 0) :
    τ = 2 - 2 * m := by omega

/-! ### Round 10d: opposite units (Theorem oppunit)

Base-point chase model: an apex triangle {x, n, μn} is coded by two
Booleans — `ay`: the apex base point w meets the base y of n (rather
than σy), and `az`: likewise for the base z of μn.  The consumed
σ-matching unit is the aligned one {yz, σy·σz} iff ay = az, and the
sign ε(x,n)·ε(x,μn) attached to the consumed unit is +1 iff ay = az.
Exactness — each unit consumed by exactly one descended triangle —
says the two covering apexes consume distinct units. -/

/-- The σ-matching unit consumed by an apex with base-point data
(ay, az): `true` = the aligned unit {yz, σy·σz}, `false` = the
crossed unit {y·σz, σy·z}. -/
def consumedUnit (ay az : Bool) : Bool := ay == az

/-- The sign ε(x,n)·ε(x,μn) determined by the base-point data. -/
def apexSign (ay az : Bool) : ℤ :=
  (if ay then 1 else -1) * (if az then 1 else -1)

/-- Bridge: the apex sign is +1 exactly on the aligned unit. -/
theorem apexSign_eq_unit (ay az : Bool) :
    apexSign ay az = if consumedUnit ay az then 1 else -1 := by
  cases ay <;> cases az <;> decide

/-- OPPOSITE UNITS: two apexes consume distinct units iff their sign
product is −1.  The covering hypothesis (each of the two units
consumed exactly once by the two apexes) is the left-hand side; the
sign law is the right. -/
theorem opposite_units (ay₁ az₁ ay₂ az₂ : Bool) :
    consumedUnit ay₁ az₁ ≠ consumedUnit ay₂ az₂
      ↔ apexSign ay₁ az₁ * apexSign ay₂ az₂ = -1 := by
  cases ay₁ <;> cases az₁ <;> cases ay₂ <;> cases az₂ <;> decide

/-- Unbalanced 4-cycle: when each apex sign is the corresponding
ε-product over its two pair edges (definitional bridge), distinct
units make the 4-cycle x₁–n–x₂–μn unbalanced:
ε(x₁n)ε(x₁μn)ε(x₂n)ε(x₂μn) = −1. -/
theorem unbalanced_four_cycle (ay₁ az₁ ay₂ az₂ : Bool) (e₁ e₂ e₃ e₄ : ℤ)
    (h₁ : apexSign ay₁ az₁ = e₁ * e₂)
    (h₂ : apexSign ay₂ az₂ = e₃ * e₄)
    (hdist : consumedUnit ay₁ az₁ ≠ consumedUnit ay₂ az₂) :
    e₁ * e₂ * e₃ * e₄ = -1 := by
  have h := (opposite_units ay₁ az₁ ay₂ az₂).mp hdist
  rw [h₁, h₂] at h
  linear_combination h

/-! ### Round 10d: the covering regroup (Theorem unbalfib, engine)

Side 1 of the two-sided evaluation: when the sides (edge sets) of a
family of triangles are pairwise disjoint and cover every edge exactly
once, the global ε-product regroups as the product of the per-side
products. -/

/-- Covering regroup: pairwise disjoint sides covering the whole edge
set turn the global ε-product into a double product over the parts. -/
theorem partition_product {E ι : Type*} [Fintype E] [DecidableEq E]
    (T : Finset ι) (side : ι → Finset E) (ε : E → ℤ)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (side i) (side j))
    (hcover : Finset.univ = T.biUnion side) :
    ∏ e : E, ε e = ∏ t ∈ T, ∏ e ∈ side t, ε e := by
  have hpd : (↑T : Set ι).PairwiseDisjoint side := fun i hi j hj hij =>
    hdisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
  calc ∏ e : E, ε e = ∏ e ∈ T.biUnion side, ε e := by rw [hcover]
    _ = ∏ t ∈ T, ∏ e ∈ side t, ε e := Finset.prod_biUnion hpd

/-- UNBALANCED TOTAL: the engine of the unbalanced-fibre theorem.  The
parts split into a balanced family P (per-side product +1) and a
family Q grouped into n pairwise-disjoint blocks of joint product −1
(the matched pairs, via opposite units); the global ε-product is
(−1)^n.  (The blocks have size two in the application — the two apex
triangles of a matched pair — but the derivation needs only the joint
product per block.) -/
theorem unbalanced_total {E ι κ : Type*} [Fintype E] [DecidableEq E]
    [DecidableEq ι]
    (P Q : Finset ι) (side : ι → Finset E) (ε : E → ℤ)
    (hPQ : Disjoint P Q)
    (hdisj : ∀ i ∈ P ∪ Q, ∀ j ∈ P ∪ Q, i ≠ j →
      Disjoint (side i) (side j))
    (hcover : Finset.univ = (P ∪ Q).biUnion side)
    (hP : ∀ t ∈ P, ∏ e ∈ side t, ε e = 1)
    (Pairs : Finset κ) (blk : κ → Finset ι) (n : ℕ)
    (hn : Pairs.card = n)
    (hblkdisj : ∀ p ∈ Pairs, ∀ q ∈ Pairs, p ≠ q →
      Disjoint (blk p) (blk q))
    (hQ : Q = Pairs.biUnion blk)
    (hblk : ∀ p ∈ Pairs, ∏ t ∈ blk p, ∏ e ∈ side t, ε e = -1) :
    ∏ e : E, ε e = (-1) ^ n := by
  have h1 : ∏ e : E, ε e = ∏ t ∈ P ∪ Q, ∏ e ∈ side t, ε e :=
    partition_product (P ∪ Q) side ε hdisj hcover
  have h2 : ∏ t ∈ P ∪ Q, ∏ e ∈ side t, ε e
      = (∏ t ∈ P, ∏ e ∈ side t, ε e) * ∏ t ∈ Q, ∏ e ∈ side t, ε e :=
    Finset.prod_union hPQ
  have hPone : ∏ t ∈ P, ∏ e ∈ side t, ε e = 1 :=
    Finset.prod_eq_one hP
  have hpd : (↑Pairs : Set κ).PairwiseDisjoint blk := fun p hp q hq hpq =>
    hblkdisj p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq
  have hQprod : ∏ t ∈ Q, ∏ e ∈ side t, ε e
      = ∏ p ∈ Pairs, ∏ t ∈ blk p, ∏ e ∈ side t, ε e := by
    rw [hQ]
    exact Finset.prod_biUnion hpd
  have hQval : (∏ p ∈ Pairs, ∏ t ∈ blk p, ∏ e ∈ side t, ε e)
      = (-1 : ℤ) ^ n := by
    rw [Finset.prod_eq_pow_card hblk, hn]
  rw [h1, h2, hPone, hQprod, hQval, one_mul]

/-- The f = 1 instance: 21 matched pairs, each with joint φ-product −1
by opposite units — the global ε-product over the edge set is −1
(equivalently, an odd number of the 21 fibre 4-cycles are
unbalanced). -/
theorem unbalanced_total_21 {E ι κ : Type*} [Fintype E] [DecidableEq E]
    [DecidableEq ι]
    (P Q : Finset ι) (side : ι → Finset E) (ε : E → ℤ)
    (hPQ : Disjoint P Q)
    (hdisj : ∀ i ∈ P ∪ Q, ∀ j ∈ P ∪ Q, i ≠ j →
      Disjoint (side i) (side j))
    (hcover : Finset.univ = (P ∪ Q).biUnion side)
    (hP : ∀ t ∈ P, ∏ e ∈ side t, ε e = 1)
    (Pairs : Finset κ) (blk : κ → Finset ι)
    (hn : Pairs.card = 21)
    (hblkdisj : ∀ p ∈ Pairs, ∀ q ∈ Pairs, p ≠ q →
      Disjoint (blk p) (blk q))
    (hQ : Q = Pairs.biUnion blk)
    (hblk : ∀ p ∈ Pairs, ∏ t ∈ blk p, ∏ e ∈ side t, ε e = -1) :
    ∏ e : E, ε e = -1 := by
  rw [unbalanced_total P Q side ε hPQ hdisj hcover hP Pairs blk 21 hn
    hblkdisj hQ hblk]
  norm_num

/-! ### Round 10f: star cycle law (Theorem starsieve)

The free orbits of a special's star induce a 2-regular simple graph
(two in-star weight-1 neighbours per free orbit, none at paired
orbits), so the free count 12 − 2(a_s + b_s) is 0 or ≥ 3 — never 2:
a_s + b_s ≠ 5. -/

/-- A 2-regular simple graph on a nonempty vertex set has at least 3
vertices. -/
theorem two_regular_min_size {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : ∀ v, G.degree v = 2) : 3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h := G.degree_lt_card_verts v
  rw [h2 v] at h
  omega

/-- Size disjunction for a 2-regular vertex set: 0 or ≥ 3. -/
theorem two_regular_card_disj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : ∀ v, G.degree v = 2) :
    Fintype.card V = 0 ∨ 3 ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Or.inl (@Fintype.card_eq_zero V _ hV)
  · exact Or.inr (two_regular_min_size G h2)

/-- Star cycle arithmetic: free = 12 − 2s with the 2-regularity size
disjunction excludes s = 5 (s stands for a_s + b_s). -/
theorem star_cycle_arith (free s : ℤ)
    (hfree : free = 12 - 2 * s)
    (hdisj : free = 0 ∨ 3 ≤ free) : s ≠ 5 := by omega

/-! ### Round 10f: the star sieve at degree one (no-leaf law) -/

/-- The star sieve restated: with a_s = 6 − deg_H(s) (six fibres per
special, deg_H(s) of them unmatched), a_s + b_s ≠ 5 is equivalent to
b_s ≠ deg_H(s) − 1. -/
theorem star_sieve_iff (as bs deg : ℤ) (ha : as = 6 - deg) :
    as + bs ≠ 5 ↔ bs ≠ deg - 1 := by omega

/-- NO LEAF: a type-b pair at s needs two distinct unmatched fibres
(b_s > 0 → deg ≥ 2), and the star sieve forbids b_s = deg − 1; hence
deg_H(s) ≠ 1 — the unmatched-fibre graph H has no leaf. -/
theorem no_leaf (bs deg : ℕ)
    (hb : 0 < bs → 2 ≤ deg)
    (hsieve : bs ≠ deg - 1) : deg ≠ 1 := by omega

/-! ### Round 10f: forced-degree bound (Theorem degbound)

At a cross-pair vertex on unmatched fibre {p,q}: the partition law
forces one edge into each of the 9 − k + deg_H(p) + deg_H(q) matched
fibres disjoint from {p,q} (the set S1), the star law two per free
star (the set S2, of size 2(2 − t)); the two sets are disjoint and
both lie in the vertex's 10-neighbourhood. -/

theorem forced_degree_bound {V : Type*} [DecidableEq V]
    (N S1 S2 : Finset V) (k dp dq t : ℤ)
    (hdisj : Disjoint S1 S2) (h1N : S1 ⊆ N) (h2N : S2 ⊆ N)
    (hN : N.card = 10)
    (hS1 : (S1.card : ℤ) = 9 - k + (dp + dq))
    (hS2 : (S2.card : ℤ) = 2 * (2 - t)) :
    dp + dq ≤ k - 3 + 2 * t := by
  have hle : (S1 ∪ S2).card ≤ N.card :=
    Finset.card_le_card (Finset.union_subset h1N h2N)
  rw [Finset.card_union_of_disjoint hdisj, hN] at hle
  have hleZ : (S1.card : ℤ) + (S2.card : ℤ) ≤ 10 := by exact_mod_cast hle
  omega

/-! ### Round 10f: slack law (Theorem slack)

Summing the pointwise degree identity x_n = (k − 3 + 2t_n) − ds_n over
the 2k cross-pair vertices, with Σ t_n = 2b (each type-b pair counted
at its two vertices) and Σ ds_n = 2·Σ_s deg_H(s)² (each fibre-degree
sum counted at both vertices), yields Σ x_n = 2(k(k−3) − Σdeg² + 2b);
X = Σ x_n / 2 is the disjoint cross–cross edge count. -/

theorem slack_sum {ι : Type*} (F : Finset ι) (x t ds : ι → ℤ)
    (k b S2 : ℤ)
    (hcard : (F.card : ℤ) = 2 * k)
    (hpt : ∀ n ∈ F, x n = k - 3 + 2 * t n - ds n)
    (ht : ∑ n ∈ F, t n = 2 * b)
    (hds : ∑ n ∈ F, ds n = 2 * S2) :
    ∑ n ∈ F, x n = 2 * (k * (k - 3) - S2 + 2 * b) := by
  calc ∑ n ∈ F, x n
      = ∑ n ∈ F, (k - 3 + 2 * t n - ds n) := Finset.sum_congr rfl hpt
    _ = (∑ n ∈ F, (k - 3 + 2 * t n)) - ∑ n ∈ F, ds n := by
        rw [Finset.sum_sub_distrib]
    _ = ((∑ _n ∈ F, (k - 3)) + ∑ n ∈ F, 2 * t n) - ∑ n ∈ F, ds n := by
        rw [Finset.sum_add_distrib]
    _ = ((F.card : ℤ) * (k - 3) + 2 * ∑ n ∈ F, t n)
          - ∑ n ∈ F, ds n := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = 2 * (k * (k - 3) - S2 + 2 * b) := by
        rw [hcard, ht, hds]; ring

end FloodSignCounting

#print axioms FloodSignCounting.tau_parity
#print axioms FloodSignCounting.tau_interior
#print axioms FloodSignCounting.tau_special
#print axioms FloodSignCounting.apexSign_eq_unit
#print axioms FloodSignCounting.opposite_units
#print axioms FloodSignCounting.unbalanced_four_cycle
#print axioms FloodSignCounting.partition_product
#print axioms FloodSignCounting.unbalanced_total
#print axioms FloodSignCounting.unbalanced_total_21
#print axioms FloodSignCounting.two_regular_min_size
#print axioms FloodSignCounting.two_regular_card_disj
#print axioms FloodSignCounting.star_cycle_arith
#print axioms FloodSignCounting.star_sieve_iff
#print axioms FloodSignCounting.no_leaf
#print axioms FloodSignCounting.forced_degree_bound
#print axioms FloodSignCounting.slack_sum
