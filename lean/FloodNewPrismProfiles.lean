/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
The prism-minus-edge incidence reduction from actual multiplicities of all
17 allowed labels: three singleton types, nine pair types, five triple types.
The number 15 in the final result counts pair columns with multiplicity.

The matching theorem's reduction to these label types and the extraction of
the row/pair counts from the skeleton are the external combinatorial bridge.
No assignment of these multiplicities is enumerated.
-/

namespace FloodNewPrismProfiles

@[ext]
structure Counts where
  A : ℕ
  B : ℕ
  C : ℕ
  Aa : ℕ
  Ab : ℕ
  Ac : ℕ
  Ba : ℕ
  Bb : ℕ
  Bc : ℕ
  Ca : ℕ
  Cb : ℕ
  Cc : ℕ
  Aac : ℕ
  Abc : ℕ
  Bac : ℕ
  Cac : ℕ
  Cab : ℕ
  deriving DecidableEq

/-- All six row counts, nine cross-pair counts, three lower-pair counts, and total. -/
structure IncidenceEquations (n : Counts) : Prop where
  rowA : n.A + n.Aa + n.Ab + n.Ac + n.Aac + n.Abc = 9
  rowB : n.B + n.Ba + n.Bb + n.Bc + n.Bac = 9
  rowC : n.C + n.Ca + n.Cb + n.Cc + n.Cac + n.Cab = 9
  rowa : n.Aa + n.Ba + n.Ca + n.Aac + n.Bac + n.Cac + n.Cab = 10
  rowb : n.Ab + n.Bb + n.Cb + n.Abc + n.Cab = 9
  rowc : n.Ac + n.Bc + n.Cc + n.Aac + n.Abc + n.Bac + n.Cac = 10
  pairAa : n.Aa + n.Aac = 1
  pairAb : n.Ab + n.Abc = 4
  pairAc : n.Ac + n.Aac + n.Abc = 5
  pairBa : n.Ba + n.Bac = 4
  pairBb : n.Bb = 1
  pairBc : n.Bc + n.Bac = 4
  pairCa : n.Ca + n.Cac + n.Cab = 5
  pairCb : n.Cb + n.Cab = 4
  pairCc : n.Cc + n.Cac = 1
  pairab : n.Cab = 1
  pairbc : n.Abc = 1
  pairac : n.Aac + n.Bac + n.Cac = 5
  total : n.A + n.B + n.C + n.Aa + n.Ab + n.Ac + n.Ba + n.Bb +
    n.Bc + n.Ca + n.Cb + n.Cc + n.Aac + n.Abc + n.Bac + n.Cac + n.Cab = 27

def profile (α β γ : ℕ) : Counts where
  A := α
  B := β
  C := γ
  Aa := 1 - α
  Ab := 3
  Ac := 4 - α
  Ba := 4 - β
  Bb := 1
  Bc := 4 - β
  Ca := 4 - γ
  Cb := 3
  Cc := 1 - γ
  Aac := α
  Abc := 1
  Bac := β
  Cac := γ
  Cab := 1

/-- Every entry of the paper's table follows from the actual incidence equations. -/
theorem full_table (n : Counts) (h : IncidenceEquations n) :
    n = profile n.Aac n.Bac n.Cac := by
  rcases h with ⟨rA, rB, rC, ra, rb, rc, pAa, pAb, pAc, pBa, pBb,
    pBc, pCa, pCb, pCc, pab, pbc, pac, ht⟩
  ext <;> dsimp [profile] <;> omega

theorem triple_constraints (n : Counts) (h : IncidenceEquations n) :
    n.Aac ≤ 1 ∧ n.Cac ≤ 1 ∧ n.Bac ≤ 4 ∧
      n.Aac + n.Bac + n.Cac = 5 := by
  have h1 := h.pairAa
  have h2 := h.pairCc
  have h3 := h.pairBa
  have h4 := h.pairac
  omega

/-- The actual reversal A↔C and a↔c on all 17 label multiplicities. -/
def reversal (n : Counts) : Counts where
  A := n.C
  B := n.B
  C := n.A
  Aa := n.Cc
  Ab := n.Cb
  Ac := n.Ca
  Ba := n.Bc
  Bb := n.Bb
  Bc := n.Ba
  Ca := n.Ac
  Cb := n.Ab
  Cc := n.Aa
  Aac := n.Cac
  Abc := n.Cab
  Bac := n.Bac
  Cac := n.Aac
  Cab := n.Abc

theorem reversal_profile (α β γ : ℕ) :
    reversal (profile α β γ) = profile γ β α := rfl

theorem reversal_involutive : Function.Involutive reversal := by
  intro n
  rfl

/-- Exactly two profiles up to the specified reversal, with the full table retained. -/
theorem two_profiles_up_to_reversal (n : Counts) (h : IncidenceEquations n) :
    (n = profile 1 4 0 ∨ reversal n = profile 1 4 0) ∨ n = profile 1 3 1 := by
  obtain ⟨ha, hg, hb, hs⟩ := triple_constraints n h
  have ht := full_table n h
  have hcases :
      (n.Aac = 1 ∧ n.Bac = 4 ∧ n.Cac = 0) ∨
      (n.Aac = 0 ∧ n.Bac = 4 ∧ n.Cac = 1) ∨
      (n.Aac = 1 ∧ n.Bac = 3 ∧ n.Cac = 1) := by omega
  rcases hcases with ⟨ha', hb', hg'⟩ | ⟨ha', hb', hg'⟩ | ⟨ha', hb', hg'⟩
  · exact Or.inl (Or.inl (by simpa [ha', hb', hg'] using ht))
  · apply Or.inl
    apply Or.inr
    rw [ht, reversal_profile, ha', hb', hg']
  · exact Or.inr (by simpa [ha', hb', hg'] using ht)

/-- Counts of singleton, pair, and triple columns, without choosing a profile. -/
theorem size_counts (n : Counts) (h : IncidenceEquations n) :
    n.A + n.B + n.C = 5 ∧
    n.Aa + n.Ab + n.Ac + n.Ba + n.Bb + n.Bc + n.Ca + n.Cb + n.Cc = 15 ∧
    n.Aac + n.Abc + n.Bac + n.Cac + n.Cab = 7 := by
  rcases h with ⟨rA, rB, rC, ra, rb, rc, pAa, pAb, pAc, pBa, pBb,
    pBc, pCa, pCb, pCc, pab, pbc, pac, ht⟩
  omega

/-- Both final tables satisfy the incidence equations; neither is excluded here. -/
theorem first_profile_incidence : IncidenceEquations (profile 1 4 0) := by
  constructor <;> norm_num [profile]

theorem second_profile_incidence : IncidenceEquations (profile 1 3 1) := by
  constructor <;> norm_num [profile]

end FloodNewPrismProfiles
