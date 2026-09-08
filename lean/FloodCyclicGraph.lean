/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodGraphFoundation
import FloodOrbitQuotient
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The graph-to-character bridge for an explicitly coordinatized cyclic action.
The input symmetry is entrywise translation invariance on I × ZMod 3.
No matrix equation or spectral identity is an input hypothesis.
Constructing these coordinates from an arbitrary automorphism is separate.
-/

open Matrix Finset

namespace FloodCyclicGraph

variable {I : Type*} [Fintype I] [DecidableEq I]
  (G : SimpleGraph (I × ZMod 3)) [DecidableRel G.Adj]

def entries (i j : I) (t : ZMod 3) : ℂ := G.adjMatrix ℂ (i,0) (j,t)

def TranslationInvariant : Prop :=
  ∀ (i j : I) (s t : ZMod 3), G.Adj (i,s) (j,t) ↔ G.Adj (i,0) (j,t-s)

omit [Fintype I] [DecidableEq I] in
theorem adjacency_is_circulant (hs : TranslationInvariant G) :
    G.adjMatrix ℂ = FloodOrbitQuotient.circulant (entries G) := by
  ext u v
  rcases u with ⟨i,s⟩
  rcases v with ⟨j,t⟩
  simp only [FloodOrbitQuotient.circulant, entries, SimpleGraph.adjMatrix_apply,
    hs i j s t]

theorem standard_character_nontrivial : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
  intro hc
  have he : (ZMod.stdAddChar (1 : ZMod 3)) = ZMod.stdAddChar (0 : ZMod 3) := by
    rw [hc]
    rfl
  have hz : (1 : ZMod 3) = 0 := ZMod.injective_stdAddChar he
  exact one_ne_zero hz

/-- The nontrivial character equation now follows from an actual SRG. -/
theorem character_equation (h : G.IsSRGWith 99 14 1 2)
    (hs : TranslationInvariant G) :
    let H := FloodOrbitQuotient.characterBlock (entries G) (ZMod.stdAddChar (N := 3))
    H * H + H = (12:ℂ) • 1 := by
  apply FloodOrbitQuotient.nontrivial_character_equation _ _ standard_character_nontrivial
  rw [← adjacency_is_circulant G hs]
  exact FloodGraphFoundation.adjacency_equation G ℂ h

/-- The trivial character equation, before identifying its real entries. -/
theorem quotient_equation (h : G.IsSRGWith 99 14 1 2)
    (hs : TranslationInvariant G) :
    let B := FloodOrbitQuotient.characterBlock (entries G) 1
    B * B + B = (12:ℂ) • 1 + (6:ℂ) • (Matrix.of fun _ _ => 1) := by
  apply FloodOrbitQuotient.trivial_character_equation
  rw [← adjacency_is_circulant G hs]
  exact FloodGraphFoundation.adjacency_equation G ℂ h

omit [DecidableEq I] in
theorem orbit_count (h : G.IsSRGWith 99 14 1 2) : Fintype.card I = 33 := by
  have hc := h.card
  simp only [Fintype.card_prod, ZMod.card] at hc
  omega

omit [DecidableEq I] in
theorem quotient_row_sum (h : G.IsSRGWith 99 14 1 2) (i : I) :
    ∑ j, FloodOrbitQuotient.characterBlock (entries G) 1 i j = (14:ℂ) := by
  have hr := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular
    (α := ℂ) (a := (1:ℂ)) (v := (i,0)) h.regular
  change (∑ v : I × ZMod 3, G.adjMatrix ℂ (i,0) v * 1) = 14 * 1 at hr
  simp only [mul_one, Fintype.sum_prod_type] at hr
  simpa only [FloodOrbitQuotient.characterBlock, entries, AddChar.one_apply,
    mul_one] using hr

def realQuotient : Matrix I I ℝ := fun i j =>
  ∑ t : ZMod 3, G.adjMatrix ℝ (i,0) (j,t)

omit [Fintype I] [DecidableEq I] in
theorem trivial_block_real :
    FloodOrbitQuotient.characterBlock (entries G) 1 =
      fun i j => (realQuotient G i j : ℂ) := by
  ext i j
  simp only [FloodOrbitQuotient.characterBlock, entries, AddChar.one_apply,
    mul_one, realQuotient, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ha : G.Adj (i,0) (j,t) <;> simp [SimpleGraph.adjMatrix_apply, ha]

theorem real_quotient_equation (h : G.IsSRGWith 99 14 1 2)
    (hs : TranslationInvariant G) :
    realQuotient G * realQuotient G + realQuotient G =
      (12:ℝ) • 1 + (6:ℝ) • (Matrix.of fun _ _ => 1) := by
  have he := quotient_equation G h hs
  dsimp only at he
  rw [trivial_block_real] at he
  ext i j
  apply Complex.ofReal_injective
  have hij := congrFun (congrFun he i) j
  by_cases heq : i = j <;>
    simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.ofReal_sum, heq] using hij

omit [DecidableEq I] in
theorem real_quotient_row_sum (h : G.IsSRGWith 99 14 1 2) (i : I) :
    ∑ j, realQuotient G i j = 14 := by
  apply Complex.ofReal_injective
  have hr := quotient_row_sum G h i
  rw [trivial_block_real] at hr
  simpa only [Complex.ofReal_sum, Complex.ofReal_ofNat] using hr

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
/-- Reversing an edge reverses the displacement of its two cyclic orbits. -/
theorem adjacency_reverse (hs : TranslationInvariant G) (i j : I) (t : ZMod 3) :
    G.Adj (i,0) (j,t) ↔ G.Adj (j,0) (i,-t) := by
  constructor
  · intro ha
    simpa only [zero_sub] using (hs j i t 0).mp ha.symm
  · intro ha
    exact ((hs j i t 0).mpr (by simpa only [zero_sub] using ha)).symm

omit [Fintype I] [DecidableEq I] in
theorem entries_reverse (hs : TranslationInvariant G) (i j : I) (t : ZMod 3) :
    entries G i j t = entries G j i (-t) := by
  simp only [entries, SimpleGraph.adjMatrix_apply, adjacency_reverse G hs i j t]

omit [Fintype I] [DecidableEq I] in
theorem entries_star (i j : I) (t : ZMod 3) :
    star (entries G i j t) = entries G i j t := by
  by_cases ha : G.Adj (i,0) (j,t) <;>
    simp [entries, SimpleGraph.adjMatrix_apply, ha]

omit [Fintype I] [DecidableEq I] in
/-- The real quotient inherits symmetry from the graph, without an additional
matrix-symmetry hypothesis. -/
theorem real_quotient_isSymm (hs : TranslationInvariant G) :
    (realQuotient G).IsSymm := by
  ext i j
  change (∑ t : ZMod 3, G.adjMatrix ℝ (j,0) (i,t)) =
    ∑ t : ZMod 3, G.adjMatrix ℝ (i,0) (j,t)
  calc
    _ = ∑ t : ZMod 3, G.adjMatrix ℝ (i,0) (j,-t) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [SimpleGraph.adjMatrix_apply, adjacency_reverse G hs j i t]
    _ = _ := by
      simpa only [Equiv.neg_apply] using
        Equiv.sum_comp (Equiv.neg (ZMod 3))
          (fun t => G.adjMatrix ℝ (i,0) (j,t))

theorem standard_character_neg (t : ZMod 3) :
    ZMod.stdAddChar (-t) = star (ZMod.stdAddChar t) := by
  change (↑(ZMod.toCircle (-t)) : ℂ) = star (↑(ZMod.toCircle t) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem standard_character_norm (t : ZMod 3) : ‖ZMod.stdAddChar t‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle t)

omit [Fintype I] [DecidableEq I] in
/-- Conjugation reverses the character displacement, so the character matrix of
the undirected graph is Hermitian. No Hermiticity is assumed as input. -/
theorem character_isHermitian (hs : TranslationInvariant G) :
    (FloodOrbitQuotient.characterBlock (entries G)
      (ZMod.stdAddChar (N := 3))).IsHermitian := by
  ext i j
  change star (∑ t : ZMod 3, entries G j i t * ZMod.stdAddChar t) =
    ∑ t : ZMod 3, entries G i j t * ZMod.stdAddChar t
  calc
    _ = ∑ t : ZMod 3, entries G i j (-t) * ZMod.stdAddChar (-t) := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [star_mul, entries_star, entries_reverse G hs j i t,
        standard_character_neg]
      exact mul_comm _ _
    _ = _ := by
      simpa only [Equiv.neg_apply] using
        Equiv.sum_comp (Equiv.neg (ZMod 3))
          (fun t => entries G i j t * ZMod.stdAddChar t)

/-- Expansion of a sum over the three cyclic coordinates; this is a fixed
coordinate identity, with no enumeration of graph configurations. -/
theorem sum_three (f : ZMod 3 → ℂ) :
    (∑ t, f t) = f 0 + f 1 + f (-1) := by
  change (∑ t : Fin 3, f t) = _
  simp [Fin.sum_univ_succ, add_assoc]
  rfl

theorem standard_character_pair_sum :
    ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (-1 : ZMod 3) = -1 := by
  have hz := AddChar.sum_eq_zero_of_ne_one standard_character_nontrivial
  rw [sum_three] at hz
  simp only [AddChar.map_zero_eq_one] at hz
  linear_combination hz

omit [Fintype I] [DecidableEq I] in
/-- The absence of loops leaves two equal diagonal-orbit entries. -/
theorem diagonal_character_real (hs : TranslationInvariant G) (i : I) :
    2 * FloodOrbitQuotient.characterBlock (entries G) ZMod.stdAddChar i i =
      -(realQuotient G i i : ℂ) := by
  have hzero : entries G i i 0 = 0 := by
    simp [entries]
  have hneg : entries G i i (-1) = entries G i i 1 :=
    (entries_reverse G hs i i 1).symm
  have hreal := congrFun (congrFun (trivial_block_real G) i) i
  simp only [FloodOrbitQuotient.characterBlock, AddChar.one_apply, mul_one] at hreal
  rw [sum_three, hzero, hneg, zero_add] at hreal
  simp only [FloodOrbitQuotient.characterBlock, sum_three, hzero, zero_mul,
    zero_add, hneg]
  rw [← mul_add, standard_character_pair_sum]
  linear_combination -hreal

omit [DecidableEq I] in
/-- The diagonal identity summed over the orbit indices. -/
theorem character_trace_double (hs : TranslationInvariant G) :
    2 * Matrix.trace
      (FloodOrbitQuotient.characterBlock (entries G) ZMod.stdAddChar) =
      -Complex.ofReal (Matrix.trace (realQuotient G)) := by
  simp only [Matrix.trace, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact diagonal_character_real G hs i

omit [DecidableEq I] in
/-- In particular, a real quotient with trace `2t` gives character trace `-t`.
The symmetry and diagonal relation have already been derived from the graph. -/
theorem character_trace_eq_neg (hs : TranslationInvariant G) (t : ℝ)
    (ht : Matrix.trace (realQuotient G) = 2 * t) :
    Matrix.trace (FloodOrbitQuotient.characterBlock (entries G) ZMod.stdAddChar) =
      -(t : ℂ) := by
  have hh := character_trace_double G hs
  rw [ht] at hh
  push_cast at hh
  linear_combination (1 / 2 : ℂ) * hh

end FloodCyclicGraph

#print axioms FloodCyclicGraph.character_equation
#print axioms FloodCyclicGraph.quotient_equation
#print axioms FloodCyclicGraph.real_quotient_isSymm
#print axioms FloodCyclicGraph.character_isHermitian
#print axioms FloodCyclicGraph.diagonal_character_real
#print axioms FloodCyclicGraph.character_trace_eq_neg
