/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodCyclicGraph
import FloodQuotientProjectors

/-! Integer orbit rows and the triangle-count trace, derived from an actual
strongly regular graph on cyclic coordinates. No row moments or trace are
assumed. Expanding the three coordinates is a fixed sum identity, not a search
over graphs or configurations. -/

namespace FloodT27QuotientRows

open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
  (G : SimpleGraph (I × ZMod 3)) [DecidableRel G.Adj]

def quotient : Matrix I I ℕ := fun i j =>
  ∑ t : ZMod 3, G.adjMatrix ℕ (i, 0) (j, t)

def triangleOrbits : Finset I :=
  Finset.univ.filter fun i => G.Adj (i, 0) (i, 1)

theorem quotient_cast (i j : I) :
    (quotient G i j : ℝ) = FloodCyclicGraph.realQuotient G i j := by
  simp only [quotient, FloodCyclicGraph.realQuotient, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ha : G.Adj (i, 0) (j, t) <;>
    simp [SimpleGraph.adjMatrix_apply, ha]

theorem quotient_symm (hs : FloodCyclicGraph.TranslationInvariant G) (i j : I) :
    quotient G i j = quotient G j i := by
  apply Nat.cast_injective (R := ℝ)
  rw [quotient_cast, quotient_cast]
  exact (FloodCyclicGraph.real_quotient_isSymm G hs).apply j i

theorem quotient_row_sum (h : G.IsSRGWith 99 14 1 2) (i : I) :
    ∑ j, quotient G i j = 14 := by
  have hr := FloodCyclicGraph.real_quotient_row_sum G h i
  simp only [← quotient_cast] at hr
  exact_mod_cast hr

theorem quotient_square_row (h : G.IsSRGWith 99 14 1 2)
    (hs : FloodCyclicGraph.TranslationInvariant G) (i : I) :
    (∑ j, (quotient G i j) ^ 2) + quotient G i i = 18 := by
  have he := congrFun (congrFun
    (FloodCyclicGraph.real_quotient_equation G h hs) i) i
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, Matrix.of_apply, mul_one] at he
  have hsym := FloodCyclicGraph.real_quotient_isSymm G hs
  have hsq : ∑ j, FloodCyclicGraph.realQuotient G i j *
      FloodCyclicGraph.realQuotient G j i =
      ∑ j, (FloodCyclicGraph.realQuotient G i j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym.apply i j]
    ring
  rw [Matrix.mul_apply, hsq] at he
  simp only [← quotient_cast] at he
  norm_num at he
  exact_mod_cast he

theorem quotient_diagonal (hs : FloodCyclicGraph.TranslationInvariant G) (i : I) :
    quotient G i i = if G.Adj (i, 0) (i, 1) then 2 else 0 := by
  have hneg : G.Adj (i, 0) (i, -1) ↔ G.Adj (i, 0) (i, 1) := by
    simpa using (FloodCyclicGraph.adjacency_reverse G hs i i (1 : ZMod 3)).symm
  unfold quotient
  change (∑ t : Fin 3, G.adjMatrix ℕ (i, 0) (i, t)) = _
  have htwo : (2 : ZMod 3) = -1 := rfl
  simp only [Fin.sum_univ_succ]
  change G.adjMatrix ℕ (i, 0) (i, 0) +
    (G.adjMatrix ℕ (i, 0) (i, 1) +
      (G.adjMatrix ℕ (i, 0) (i, 2) + 0)) = _
  rw [htwo]
  by_cases ha : G.Adj (i, 0) (i, 1) <;>
    simp [SimpleGraph.adjMatrix_apply, hneg, ha]

theorem quotient_trace (hs : FloodCyclicGraph.TranslationInvariant G) :
    Matrix.trace (FloodCyclicGraph.realQuotient G) =
      2 * (triangleOrbits G).card := by
  simp only [Matrix.trace, ← quotient_cast, quotient_diagonal G hs,
    Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero]
  simp [triangleOrbits, Finset.sum_boole, ← Finset.mul_sum]

theorem ranks_from_triangle_count (h : G.IsSRGWith 99 14 1 2)
    (hs : FloodCyclicGraph.TranslationInvariant G)
    (ht : (triangleOrbits G).card = 27) :
    (FloodQuotientProjectors.P3 (FloodCyclicGraph.realQuotient G)).rank = 24 ∧
    (FloodQuotientProjectors.Pm4 (FloodCyclicGraph.realQuotient G)).rank = 8 := by
  apply FloodQuotientProjectors.ranks_t27 _
    (FloodCyclicGraph.orbit_count G h)
    (FloodCyclicGraph.real_quotient_isSymm G hs)
    (FloodCyclicGraph.real_quotient_row_sum G h)
    (FloodCyclicGraph.real_quotient_equation G h hs)
  rw [quotient_trace G hs, ht]
  norm_num

theorem triangle_off_diagonal_binary (h : G.IsSRGWith 99 14 1 2)
    (hs : FloodCyclicGraph.TranslationInvariant G) (i : I)
    (hi : G.Adj (i, 0) (i, 1)) (j : I) (hij : j ≠ i) :
    quotient G i j = 0 ∨ quotient G i j = 1 := by
  have hd : quotient G i i = 2 := by rw [quotient_diagonal G hs]; simp [hi]
  have hrow := quotient_row_sum G h i
  have hsq := quotient_square_row G h hs i
  have he : ∑ k ∈ Finset.univ.erase i, quotient G i k = 12 := by
    have hz := Finset.add_sum_erase Finset.univ (fun k => quotient G i k)
      (Finset.mem_univ i)
    rw [hrow, hd] at hz
    omega
  have he2 : ∑ k ∈ Finset.univ.erase i, (quotient G i k) ^ 2 = 12 := by
    have hz := Finset.add_sum_erase Finset.univ (fun k => (quotient G i k) ^ 2)
      (Finset.mem_univ i)
    rw [hd] at hz hsq
    omega
  have hle : ∀ k : I, quotient G i k ≤ (quotient G i k) ^ 2 := by
    intro k
    nlinarith
  have hz : ∑ k ∈ Finset.univ.erase i,
      ((quotient G i k) ^ 2 - quotient G i k) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun k _ => hle k), he, he2]
  have hj := Finset.sum_eq_zero_iff.mp hz j (by simp [hij])
  have hj' := Nat.sub_eq_zero_iff_le.mp hj
  have : quotient G i j ≤ 1 := by nlinarith
  omega

theorem independent_row_le_two (h : G.IsSRGWith 99 14 1 2)
    (hs : FloodCyclicGraph.TranslationInvariant G) (i : I)
    (hi : ¬G.Adj (i, 0) (i, 1)) (j : I) : quotient G i j ≤ 2 := by
  have hd : quotient G i i = 0 := by rw [quotient_diagonal G hs]; simp [hi]
  have hrow := quotient_row_sum G h i
  have hsq := quotient_square_row G h hs i
  have hle : ∀ k : I, quotient G i k ≤ (quotient G i k) ^ 2 := by
    intro k
    nlinarith
  have hz : ∑ k, ((quotient G i k) ^ 2 - quotient G i k) = 4 := by
    rw [Finset.sum_tsub_distrib _ (fun k _ => hle k), hrow]
    rw [hd, Nat.add_zero] at hsq
    rw [hsq]
  have hj : (quotient G i j) ^ 2 - quotient G i j ≤ 4 := by
    rw [← hz]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have : (quotient G i j) ^ 2 ≤ quotient G i j + 4 := by omega
  nlinarith

theorem independent_row_counts (h : G.IsSRGWith 99 14 1 2)
    (hs : FloodCyclicGraph.TranslationInvariant G) (i : I)
    (hi : ¬G.Adj (i, 0) (i, 1)) :
    (Finset.univ.filter fun j => quotient G i j = 2).card = 2 ∧
    (Finset.univ.filter fun j => quotient G i j = 1).card = 10 := by
  have hb := independent_row_le_two G h hs i hi
  have hf := quotient_row_sum G h i
  have hsquare := quotient_square_row G h hs i
  have hd : quotient G i i = 0 := by rw [quotient_diagonal G hs]; simp [hi]
  rw [hd, Nat.add_zero] at hsquare
  have hpoint (j : I) : quotient G i j =
      (if quotient G i j = 1 then 1 else 0) +
      2 * (if quotient G i j = 2 then 1 else 0) := by
    by_cases h1 : quotient G i j = 1
    · simp [h1]
    · by_cases h2 : quotient G i j = 2
      · simp [h2]
      · have h0 : quotient G i j = 0 := by have := hb j; omega
        simp [h0]
  have hsquarepoint (j : I) : (quotient G i j) ^ 2 =
      (if quotient G i j = 1 then 1 else 0) +
      4 * (if quotient G i j = 2 then 1 else 0) := by
    by_cases h1 : quotient G i j = 1
    · simp [h1]
    · by_cases h2 : quotient G i j = 2
      · simp [h2]
      · have h0 : quotient G i j = 0 := by have := hb j; omega
        simp [h0]
  simp_rw [hpoint] at hf
  simp_rw [hsquarepoint] at hsquare
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hf hsquare
  omega

end FloodT27QuotientRows
