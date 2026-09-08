/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodCensusMaster.lean — Rounds 10g–10i support (f = 1 involution
campaign): the balance law, the MASTER CENSUS FORMULA, its parity
corollaries, the corrected C₆ ledger, and the copy-colouring clash core
of the K₂,₃ kill.

Axiomatization convention (as in FloodA21.lean): the combinatorial
incidence system of flood-spectrum.tex is supplied as integer-equation
hypotheses; the theorems certify the LINEAR ELIMINATION and PARITY
content of Rounds 10g–10i, i.e. exactly the steps performed by hand in
the paper.  Sources:

  * Round 10g (thm:balance, thm:k23census): balance_law,
    even_alignment, even_alignment_even.
  * Round 10i (thm:master): master_formula — the elimination
    2·(edge-triple census) − (cross-degree identity) with
    T_H = 126 + 2(2a + b), E_ac = 2k(9−k) + 2·Σdeg², a = 21 − k,
    closing to  N_aaa + 2κ + N_xxx = 3(k² − 9k + 70 − Σdeg²).
    master_elimination_check records the polynomial identity behind it;
    k23_census_value / c6_census_value pin the paper's instantiations
    66 (K₂,₃, Σdeg² = 30) and 84 (C₆, Σdeg² = 24).
  * Round 10i parity: sq_parity_sum (handshake ⇒ Σdeg² even),
    nxxx_even (N_xxx always even).
  * Round 10i corrected C₆ ledger: c6_ledger, c6_kappa_forced
    (κ = 2 exactly; the sole surviving k = 6 branch).
  * Round 10h (thm:k23dead — SOUND; the C₆ claim of thm:c6dead is
    retracted): attachment_propagation / k23_propagation_clash (the
    pair-matching law propagates attachment agreement; agree-here,
    disagree-there forces a second neighbour), k23_count_clash (the
    common-neighbour count is all-of-5/6 or 0, never the required 1).

The concrete census counts (A₃ = 105/33/40) and the connectivity of the
attachment fibre graphs are certified by kernel decide in the companion
file FloodCensusCounts.lean (independent, no import between them).

Kernel-verified; no sorry; standard axioms only.
-/

import Mathlib

open Finset

namespace FloodCensus

/- ================================================================
   Round 10g: the balance law
   ================================================================ -/

/-- BALANCE LAW (thm:balance).  A type-a pair with `d` disjoint matched
fibres has both elements at interior degree 10: `d` type-a edges plus
`s_i` cross-neighbours each.  Both cross-shares are pinned to `10 − d`,
hence equal: the pair splits its cross-neighbourhood exactly in half. -/
theorem balance_law (d s1 s2 : ℤ) (h1 : d + s1 = 10) (h2 : d + s2 = 10) :
    s1 = 10 - d ∧ s2 = 10 - d ∧ s1 = s2 := by
  omega

/-- Even-alignment arithmetic (corollary of the balance law): if a
matched fibre's `m` cross-neighbours split as `m − j` non-aligned plus
`2i` from aligned complete cross-pairs (two vertices each), the aligned
count `j` equals `2i`. -/
theorem even_alignment (m j i : ℕ) (h : (m - j) + 2 * i = m) (hj : j ≤ m) :
    j = 2 * i := by
  omega

/-- Hence a matched fibre seeing only complete cross-pairs aligns an
EVEN number of them (thm:balance, final clause). -/
theorem even_alignment_even (m j i : ℕ) (h : (m - j) + 2 * i = m)
    (hj : j ≤ m) : Even j :=
  ⟨i, by omega⟩

/- ================================================================
   Round 10i: the master census formula
   ================================================================ -/

/-- MASTER CENSUS FORMULA (thm:master).  Hypotheses are the incidence
system of Round 10i over the four edge classes: `h2` the cross-degree
identity (aax/axx incidences against E_ac minus the four-fold slack and
cross-apex correction), `h5` the interior triple census, `hTH` the
triple total, `hEac` the a–cross edge count, `ha` the k-collapse of the
type-a count.  Linear elimination (2·h5 − h2, then substitution) closes
to the exact identity valid for EVERY shape (H, M):

  N_aaa + 2κ + N_xxx = 3(k² − 9k + 70 − Σ_s deg_H(s)²). -/
theorem master_formula
    (Naaa Naax Naxx Nxxx TH Eac k b kap a S2 : ℤ)
    (h2 : 2 * (Naax + Naxx) = 3 * Eac - 4 * (2 * k - b - kap))
    (h5 : Naaa + Naax + Naxx + Nxxx = TH)
    (hTH : TH = 126 + 2 * (2 * a + b))
    (hEac : Eac = 2 * k * (9 - k) + 2 * S2)
    (ha : a = 21 - k) :
    Naaa + 2 * kap + Nxxx = 3 * (k ^ 2 - 9 * k + 70 - S2) := by
  have hdouble :
      2 * (Naaa + 2 * kap + Nxxx) = 2 * (3 * (k ^ 2 - 9 * k + 70 - S2)) := by
    subst hTH hEac ha
    linear_combination 2 * h5 - h2
  linarith

/-- The polynomial identity behind the elimination, recorded standalone:
2·T_H − 3·E_ac + 4(2k − b) = 6(k² − 9k + 70 − Σdeg²) after substituting
T_H, E_ac and a = 21 − k.  (The hand-check of Round 10i.) -/
theorem master_elimination_check (k b S2 : ℤ) :
    2 * (126 + 2 * (2 * (21 - k) + b)) - 3 * (2 * k * (9 - k) + 2 * S2)
      + 4 * (2 * k - b) = 6 * (k ^ 2 - 9 * k + 70 - S2) := by
  ring

/-- K₂,₃ instantiation of the master formula's right side: k = 6,
Σdeg² = 30 gives 66 — the forced N_aaa of thm:k23census (κ = N_xxx = 0
there, forced by X = 0). -/
theorem k23_census_value : (3 : ℤ) * (6 ^ 2 - 9 * 6 + 70 - 30) = 66 := by
  norm_num

/-- C₆ instantiation: k = 6, Σdeg² = 24 gives 84 — the corrected ledger
reads N_aaa = 84 − 2κ (N_xxx = 0 in the all-type-b unit-slack regime). -/
theorem c6_census_value : (3 : ℤ) * (6 ^ 2 - 9 * 6 + 70 - 24) = 84 := by
  norm_num

/- ================================================================
   Round 10i: parity corollaries
   ================================================================ -/

/-- n² − n = n(n − 1) is even: the pointwise engine of the square-sum
parity law. -/
theorem even_sq_sub_self (n : ℤ) : Even (n ^ 2 - n) := by
  rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

/-- Square-sum parity: an even degree sum forces an even Σdeg².  (With
the handshake lemma this makes S2 = Σ_s deg_H(s)² even for every H —
the parity input of nxxx_even.) -/
theorem sq_parity_sum {ι : Type*} (s : Finset ι) (d : ι → ℤ)
    (h : Even (∑ i ∈ s, d i)) : Even (∑ i ∈ s, d i ^ 2) := by
  have hdiff : Even (∑ i ∈ s, (d i ^ 2 - d i)) :=
    Finset.sum_induction _ Even (fun _ _ ha hb => ha.add hb)
      ⟨0, by norm_num⟩ (fun i _ => even_sq_sub_self (d i))
  rw [Finset.sum_sub_distrib] at hdiff
  exact (Int.even_sub.mp hdiff).mpr h

/-- N_xxx is ALWAYS EVEN (thm:master, parity clause): the master formula
with N_aaa = 2α (each aligned matched triple contributes an aaa-pair)
and Σdeg² even forces N_xxx ≡ 3(k² − 9k) ≡ k(k − 9) ≡ 0 (mod 2). -/
theorem nxxx_even (Naaa Nxxx kap k S2 alpha : ℤ)
    (hmaster : Naaa + 2 * kap + Nxxx = 3 * (k ^ 2 - 9 * k + 70 - S2))
    (hNaaa : Naaa = 2 * alpha) (hS2 : Even S2) : Even Nxxx := by
  have hk : Even (k ^ 2 - k) := even_sq_sub_self k
  rw [Int.even_iff] at hS2 hk ⊢
  revert hmaster hk
  generalize k ^ 2 = q
  intro hmaster hk
  omega

/- ================================================================
   Round 10i: the corrected C₆ ledger
   ================================================================ -/

/-- Corrected C₆ ledger (Round 10i): with N_aaa = 84 − 2κ, the supply
bound 2·A₃ = 80 forces κ ≥ 2, and N_aax = 72 + 6κ against the ceiling
84 forces κ ≤ 2. -/
theorem c6_ledger (kap : ℤ) (hk : 0 ≤ kap) :
    (84 - 2 * kap ≤ 80 → 2 ≤ kap) ∧ (72 + 6 * kap ≤ 84 → kap ≤ 2) := by
  omega

/-- Both bounds together: κ = 2 EXACTLY — the sole surviving k = 6
branch (C₆ with two cross-apex pairs). -/
theorem c6_kappa_forced (kap : ℤ)
    (hlow : 84 - 2 * kap ≤ 80) (hhigh : 72 + 6 * kap ≤ 84) : kap = 2 := by
  omega

/- ================================================================
   Round 10h: the copy-colouring clash (K₂,₃ kill core)
   ================================================================ -/

/-- Propagation step of the copy-colouring argument (thm:k23dead).
A matched pair is a two-point choice (`Bool`); the pair-matching law
says each element of pair g has EXACTLY ONE neighbour in pair g'.  If
n's chosen elements at g, g' are adjacent (coherent attachment) and
likewise μn's, then agreement at g propagates to g'. -/
theorem attachment_propagation
    (adj : Bool → Bool → Prop)
    (hone : ∀ h : Bool, ∃! h' : Bool, adj h h')
    (ng ng' mg mg' : Bool)
    (hn : adj ng ng') (hm : adj mg mg') (hagree : ng = mg) :
    ng' = mg' := by
  subst hagree
  obtain ⟨w, -, huniq⟩ := hone ng
  exact (huniq ng' hn).trans (huniq mg' hm).symm

/-- The clash form: agree at g but disagree at g' is impossible — the
common element at g would need two distinct neighbours in g',
contradicting the pair-matching law. -/
theorem k23_propagation_clash
    (adj : Bool → Bool → Prop)
    (hone : ∀ h : Bool, ∃! h' : Bool, adj h h')
    (ng ng' mg mg' : Bool)
    (hn : adj ng ng') (hm : adj mg mg')
    (hagree : ng = mg) (hdisagree : ng' ≠ mg') : False :=
  hdisagree (attachment_propagation adj hone ng ng' mg mg' hn hm hagree)

/-- The final clash of thm:k23dead: once the attachment index is
constant per cross vertex, a pair's interior common-neighbour count is
all of its candidates (c = 5 or 6, when the indices agree) or 0 — never
the 1 required by LAW A. -/
theorem k23_count_clash (c count : ℤ) (hc : c = 5 ∨ c = 6) (same : Bool)
    (hcount : count = if same then c else 0) : count ≠ 1 := by
  rcases hc with rfl | rfl <;> split at hcount <;> omega

end FloodCensus

#print axioms FloodCensus.balance_law
#print axioms FloodCensus.even_alignment_even
#print axioms FloodCensus.master_formula
#print axioms FloodCensus.sq_parity_sum
#print axioms FloodCensus.nxxx_even
#print axioms FloodCensus.c6_ledger
#print axioms FloodCensus.c6_kappa_forced
#print axioms FloodCensus.k23_propagation_clash
#print axioms FloodCensus.k23_count_clash
