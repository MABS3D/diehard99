/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodLabelMatching
import FloodCharacterBlocks

/-!
# Label matching from the full character equation and real edge coverage

This module closes the alignment interface of `FloodLabelMatching.degree_le_one`.
For a skeleton edge covered by a label, real edge coverage forces its unique
covering column and the absence of a common skeleton neighbor. Consequently
the G² entry is zero; the top character equation determines the edge phase.
The mixed character equation and the real row demand then give degree <= 1.

All inputs are at quotient level: actual finite labels, skeleton support,
the full character matrix polynomial, norm bounds, real edge coverage, and
the real mixed row demand. No independent alignment, top-block equation,
or mixed character equation is assumed. Constructing these quotient data
from an SRG and its order-three automorphism remains a graph-level task.
No new axioms, omitted proofs, or configuration enumeration are used.
-/

namespace FloodLabelMatchingBridge

open Matrix Finset

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]

omit [DecidableEq P] in
/-- Support on the skeleton converts absence of common neighbors into an
exact vanishing entry of the complex matrix square. -/
theorem square_entry_zero_of_no_common
    (N : SimpleGraph P) [DecidableRel N.Adj] (G : Matrix P P ℂ)
    (hGzero : ∀ r q, ¬ N.Adj r q → G r q = 0)
    (p q : P)
    (hcommon : (Finset.univ.filter (fun r => N.Adj p r ∧ N.Adj q r)).card = 0) :
    (G * G) p q = 0 := by
  have hempty := Finset.card_eq_zero.mp hcommon
  change ∑ r, G p r * G r q = 0
  apply Finset.sum_eq_zero
  intro r _
  by_cases hpr : N.Adj p r
  · have hrq : ¬ N.Adj r q := by
      intro hrq
      have hr : r ∈ Finset.univ.filter (fun r => N.Adj p r ∧ N.Adj q r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr, hrq.symm⟩
      rw [hempty] at hr
      exact Finset.notMem_empty r hr
    simp [hGzero r q hrq]
  · simp [hGzero p r hpr]

/-- The phase alignment needed by the norm proof follows from the full
character polynomial and the real edge-coverage law. -/
theorem edge_alignment_from_character
    (S : B → Finset P) (N : SimpleGraph P) [DecidableRel N.Adj]
    (G : Matrix P P ℂ) (Y : Matrix P B ℂ) (F : Matrix B B ℂ)
    (hYzero : ∀ r j, r ∉ S j → Y r j = 0)
    (hYunit : ∀ r j, r ∈ S j → ‖Y r j‖ = 1)
    (hGzero : ∀ r q, ¬ N.Adj r q → G r q = 0)
    (hchar : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12 : ℂ) • 1)
    (hcoverage : ∀ p q, N.Adj p q →
      (Finset.univ.filter (fun j => p ∈ S j ∧ q ∈ S j)).card +
      (Finset.univ.filter (fun r => N.Adj p r ∧ N.Adj q r)).card = 1)
    (p q : P) (u : B) (hpu : p ∈ S u) (hqu : q ∈ S u) (hpq : N.Adj p q) :
    G p q * Y q u = Y p u := by
  let covers : Finset B := Finset.univ.filter (fun j => p ∈ S j ∧ q ∈ S j)
  have hu : u ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu, hqu⟩
  have hunique := FloodLabelMatching.unique_edge_cover covers u hu
    (Finset.univ.filter (fun r => N.Adj p r ∧ N.Adj q r)).card
    (hcoverage p q hpq)
  have hGG : (G * G) p q = 0 :=
    square_entry_zero_of_no_common N G hGzero p q hunique.1
  have hcover : ∀ j, p ∈ S j → q ∈ S j → j = u := by
    intro j hpj hqj
    have hj : j ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hqj⟩
    rw [hunique.2] at hj
    exact Finset.mem_singleton.mp hj
  have htopMatrix := (FloodCharacterBlocks.block_equations G Y F hchar).1
  have htopEntry := congrArg (fun T : Matrix P P ℂ => T p q) htopMatrix
  have htop : ∑ j, Y p j * star (Y q j) = G p q := by
    change (Y * Y.conjTranspose) p q =
      ((12 : ℂ) • (1 : Matrix P P ℂ)) p q + G p q - (G * G) p q at htopEntry
    rw [hGG] at htopEntry
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hpq.ne] using htopEntry
  exact FloodLabelMatching.edge_phase_alignment S Y p q u (G p q)
    hYzero hcover (hYunit q u hqu) htop

/-- Label matching with no alignment premise: every complex identity used
by `degree_le_one` is extracted from the single full character equation. -/
theorem degree_le_one_from_quotient
    (S : B → Finset P) (N : SimpleGraph P) [DecidableRel N.Adj]
    (G : Matrix P P ℂ) (Y : Matrix P B ℂ) (F : Matrix B B ℂ)
    (D : B → B → ℕ)
    (hYzero : ∀ r j, r ∉ S j → Y r j = 0)
    (hYunit : ∀ r j, r ∈ S j → ‖Y r j‖ = 1)
    (hGzero : ∀ r q, ¬ N.Adj r q → G r q = 0)
    (hF : ∀ j u, ‖F j u‖ ≤ (D j u : ℝ))
    (hchar : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12 : ℂ) • 1)
    (hcoverage : ∀ p q, N.Adj p q →
      (Finset.univ.filter (fun j => p ∈ S j ∧ q ∈ S j)).card +
      (Finset.univ.filter (fun r => N.Adj p r ∧ N.Adj q r)).card = 1)
    (p : P) (u : B) (hpu : p ∈ S u)
    (hreal : (∑ j ∈ Finset.univ.filter (fun j => p ∈ S j), D j u) +
      ((S u).filter (fun q => N.Adj p q)).card = 3) :
    ((S u).filter (fun q => N.Adj p q)).card ≤ 1 := by
  have halign : ∀ q ∈ S u, N.Adj p q → G p q * Y q u = Y p u := by
    intro q hqu hpq
    exact edge_alignment_from_character S N G Y F hYzero hYunit hGzero hchar
      hcoverage p q u hpu hqu hpq
  have hmixedMatrix := (FloodCharacterBlocks.block_equations G Y F hchar).2.1
  have hmixed : ∑ j, Y p j * F j u = -(∑ q, G p q * Y q u) := by
    have h := congrArg (fun T : Matrix P B ℂ => T p u) hmixedMatrix
    simpa [Matrix.mul_apply] using h
  exact FloodLabelMatching.degree_le_one S N Y G F D p u hpu
    hYzero hYunit hGzero (fun j => hF j u) halign hmixed hreal

end FloodLabelMatchingBridge

#print axioms FloodLabelMatchingBridge.degree_le_one_from_quotient
