/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import FloodAsymmetryRootFrame
import FloodAsymmetryExteriorOperator
import FloodQuotientProjectors

section

/-!
# Counting columns in small spans

The diagonal of a symmetric matrix induces a quadratic condition on the
coefficients of each column in a given span. Fixing all but one coefficient
leaves at most two solutions. The two signs of each projective direction
account for both of these copies in the cardinality bound.
-/

namespace FloodAsymmetryColumnSpan

open Finset Matrix
open scoped BigOperators

noncomputable section

variable {F I U : Type*} [Field F]

private theorem quadratic_shift [Fintype I] [DecidableEq I]
    (D : Matrix I I F) (hSymm : Dᵀ = D) (i : I) (x : I → F) (t : F) :
    (x + Pi.single i t) ⬝ᵥ (D *ᵥ (x + Pi.single i t)) =
      x ⬝ᵥ (D *ᵥ x) + t * (2 * (D *ᵥ x) i + D i i * t) := by
  have hCross : x ⬝ᵥ (D *ᵥ Pi.single i t) = (D *ᵥ x) i * t := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_single]
  have hDiag : (D *ᵥ Pi.single i t) i = D i i * t := dotProduct_single _ _ _
  rw [mulVec_add, dotProduct_add]
  simp only [add_dotProduct, hCross, single_dotProduct, hDiag]
  ring

private def quadraticLevel [Fintype F] [Fintype I] (D : Matrix I I F) (c : F) :
    Finset (I → F) := by
  classical
  exact univ.filter (fun x => x ⬝ᵥ (D *ᵥ x) = c)

private theorem mem_quadraticLevel [Fintype F] [Fintype I] (D : Matrix I I F) (c : F) (x : I → F) :
    x ∈ quadraticLevel D c ↔ x ⬝ᵥ (D *ᵥ x) = c := by
  simp [quadraticLevel]

private theorem card_quadratic_level_le [Fintype F] [Fintype I] [DecidableEq I]
    (D : Matrix I I F) (hSymm : Dᵀ = D) (i : I) (hDiag : D i i ≠ 0) (c : F) :
    (quadraticLevel D c).card ≤ (Fintype.card F) ^ (Fintype.card I - 1) * 2 := by
  classical
  let level := quadraticLevel D c
  let Rest := ↥((univ : Finset I).erase i)
  let restrict (x : I → F) (j : Rest) := x j.val
  have hFiber (r : Rest → F) : (level.filter (fun x => restrict x = r)).card ≤ 2 := by
    let fiber := level.filter (fun x => restrict x = r)
    by_cases h : fiber.Nonempty
    · obtain ⟨x, hx⟩ := h
      let other := x + Pi.single i (-(2 * (D *ᵥ x) i) / D i i)
      have hSub : fiber ⊆ {x, other} := by
        intro y hy
        obtain ⟨hxLevel, hxRest⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyLevel, hyRest⟩ := Finset.mem_filter.mp hy
        let t := y i - x i
        have hShift : y = x + Pi.single i t := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [t]
          · have he := congrFun (hyRest.trans hxRest.symm)
              ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
            change y j = x j at he
            simp [he, Pi.single_eq_of_ne hj]
        have hProd : t * (2 * (D *ᵥ x) i + D i i * t) = 0 := by
          have he := quadratic_shift D hSymm i x t
          rw [← hShift, (mem_quadraticLevel D c x).mp hxLevel,
            (mem_quadraticLevel D c y).mp hyLevel] at he
          linear_combination -he
        rcases mul_eq_zero.mp hProd with ht | ht
        · have hyx : y = x := by simpa [ht] using hShift
          simp [hyx]
        · have ht' : t = -(2 * (D *ᵥ x) i) / D i i := by
            apply (eq_div_iff hDiag).mpr
            linear_combination ht
          have hyo : y = other := by
            dsimp only [other]
            rw [← ht', ← hShift]
          simp [hyo]
      have hPair := Finset.card_insert_le (a := x) (s := {other})
      exact (Finset.card_le_card hSub).trans (by simpa using hPair)
    · have he : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      change fiber.card ≤ 2
      simp [he]
  change level.card ≤ _
  calc
    _ = ∑ r : Rest → F, (level.filter (fun x => restrict x = r)).card :=
      Finset.card_eq_sum_card_fiberwise (f := restrict) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _r : Rest → F, (2 : ℕ) := Finset.sum_le_sum (fun r _ => hFiber r)
    _ = _ := by
      simp [Rest]

section CountingColumns

variable [Fintype F] [DecidableEq U]

/-- Available indices whose columns lie in the chosen span. -/
def columnsInSpan (M : Matrix U U F) (positions available : Finset U) : Finset U := by
  classical
  exact available.filter (fun i => M.col i ∈ Submodule.span F (M.col '' (positions : Set U)))

omit [Fintype F] [DecidableEq U] in
theorem mem_columnsInSpan (M : Matrix U U F) (positions available : Finset U) (i : U) :
    i ∈ columnsInSpan M positions available ↔
      i ∈ available ∧ M.col i ∈ Submodule.span F (M.col '' (positions : Set U)) := by
  simp [columnsInSpan]

/-- A constant nonzero diagonal bounds the number of pairwise independent
columns in a span. The coefficient bound applies also to redundant
spanning indices. -/
theorem card_columns_in_span_le (M : Matrix U U F) (hSymm : Mᵀ = M)
    (d : F) (hd : d ≠ 0) (hDiag : ∀ i, M i i = d) (hTwo : (2 : F) ≠ 0)
    (hPair : ∀ {i j : U}, i ≠ j → LinearIndepOn F M.col ({i, j} : Set U))
    (positions available : Finset U) (hNonempty : positions.Nonempty) :
    (columnsInSpan M positions available).card ≤
      (Fintype.card F) ^ (positions.card - 1) := by
  classical
  let E := M.submatrix id (Subtype.val : ↥positions → U)
  let D := M.submatrix (Subtype.val : ↥positions → U) (Subtype.val : ↥positions → U)
  have hD : Dᵀ = D := by
    dsimp only [D]
    rw [transpose_submatrix, hSymm]
  let InSpan := ↥(columnsInSpan M positions available)
  let Level := quadraticLevel D d
  have hRange : Set.range (fun i : ↥positions => M.col i.val) = M.col '' (positions : Set U) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hRep (x : InSpan) : ∃ v : ↥positions → F, E *ᵥ v = M.col x.val := by
    have h : M.col x.val ∈ Submodule.span F (Set.range (fun i : ↥positions => M.col i.val)) := by
      rw [hRange]
      exact ((mem_columnsInSpan M positions available x.val).mp x.property).2
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
    refine ⟨v, funext (fun u => ?_)⟩
    calc
      (E *ᵥ v) u = ∑ i : ↥positions, v i * M u i.val := by
        rw [mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact mul_comm (M u i.val) (v i)
      _ = _ := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply] using congrFun hv u
  let coeff (x : InSpan) : ↥positions → F := (hRep x).choose
  have hEval (x : InSpan) : E *ᵥ coeff x = M.col x.val := (hRep x).choose_spec
  have hNorm (x : InSpan) : coeff x ⬝ᵥ (D *ᵥ coeff x) = d := by
    have hRestrict (i : ↥positions) : (D *ᵥ coeff x) i = (E *ᵥ coeff x) i.val := rfl
    calc
      _ = ∑ i : ↥positions, coeff x i * M i.val x.val := by
        simp only [dotProduct, hRestrict, hEval, col_apply]
      _ = (E *ᵥ coeff x) x.val := by
        rw [mulVec, dotProduct]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change coeff x i * M i.val x.val = M x.val i.val * coeff x i
        rw [show M x.val i.val = M i.val x.val from congrFun (congrFun hSymm i.val) x.val, mul_comm]
      _ = _ := (congrFun (hEval x) x.val).trans (hDiag x.val)
  let sign (b : Bool) : F := if b then 1 else -1
  have hSignSq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
  have hSignNe (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign]
  have hSignInj : Function.Injective sign := by
    have h : (1 : F) ≠ -1 := by
      intro he
      apply hTwo
      linear_combination he
    intro a b he
    cases a <;> cases b <;> simp_all [sign]
  let encode (p : InSpan × Bool) : ↥Level :=
    ⟨sign p.2 • coeff p.1, (mem_quadraticLevel D d _).mpr (by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hNorm,
        ← mul_assoc, hSignSq, one_mul])⟩
  have hRead (p : InSpan × Bool) : E *ᵥ (encode p).val = sign p.2 • M.col p.1.val := by
    change E *ᵥ (sign p.2 • coeff p.1) = _
    rw [mulVec_smul, hEval]
  have hInjective : Function.Injective encode := by
    intro p q he
    have hv := congrArg (fun v : ↥Level => E *ᵥ v.val) he
    have hEq := (hRead p).symm.trans (hv.trans (hRead q))
    have hpq : p.1.val = q.1.val := by
      by_contra hne
      have hZero : sign p.2 • M.col p.1.val + (-sign q.2) • M.col q.1.val = 0 := by
        rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
        exact hEq
      exact hSignNe p.2 (((LinearIndepOn.pair_iff M.col hne).mp (hPair hne) _ _ hZero).1)
    have hSign : sign p.2 * d = sign q.2 * d := by
      have h := congrFun hEq p.1.val
      change sign p.2 * M p.1.val p.1.val = sign q.2 * M p.1.val q.1.val at h
      rwa [← hpq, hDiag] at h
    exact Prod.ext (Subtype.ext hpq) (hSignInj (mul_right_cancel₀ hd hSign))
  have hCount : Fintype.card InSpan * 2 ≤ Level.card := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective encode hInjective
  obtain ⟨i, hi⟩ := hNonempty
  have hUpper : Level.card ≤ (Fintype.card F) ^ (positions.card - 1) * 2 := by
    simpa only [Fintype.card_coe] using
      card_quadratic_level_le D hD ⟨i, hi⟩ (show D ⟨i, hi⟩ ⟨i, hi⟩ ≠ 0 from fun h =>
        hd ((hDiag i).symm.trans h)) d
  have h := Nat.le_of_mul_le_mul_right (hCount.trans hUpper) (by decide)
  simpa only [InSpan, Fintype.card_coe] using h

end CountingColumns

section CountingIndependentSets

variable [DecidableEq U]

private def independentChoices (M : Matrix U U F) (available : Finset U) (j : ℕ) :
    Finset (Finset U) := by
  classical
  exact (available.powersetCard j).filter (fun s => LinearIndepOn F M.col (s : Set U))

omit [DecidableEq U] in
private theorem mem_independentChoices (M : Matrix U U F) (available : Finset U) (j : ℕ)
    (s : Finset U) : s ∈ independentChoices M available j ↔
      s ⊆ available ∧ s.card = j ∧ LinearIndepOn F M.col (s : Set U) := by
  simp [independentChoices, Finset.mem_powersetCard, and_assoc]

/-- Count the choices of one further index. A larger independent set
has at most one record for each possible last index. -/
private theorem card_independentChoices_mul_le_succ (M : Matrix U U F) (available : Finset U)
    (j bound : ℕ)
    (hSpan : ∀ s ∈ independentChoices M available j, (columnsInSpan M s available).card ≤ bound) :
    (independentChoices M available j).card * (available.card - bound) ≤
      (independentChoices M available (j + 1)).card * (j + 1) := by
  classical
  let Small := ↥(independentChoices M available j)
  let Options (s : Small) := ↥(available \ columnsInSpan M s.val available)
  let Source := Σ s : Small, Options s
  let Target := Σ s : ↥(independentChoices M available (j + 1)), ↥s.val
  have hAvailable (p : Source) : p.2.val ∈ available := (Finset.mem_sdiff.mp p.2.property).1
  have hOut (p : Source) : M.col p.2.val ∉ Submodule.span F (M.col '' (p.1.val : Set U)) :=
    fun h => (Finset.mem_sdiff.mp p.2.property).2
      ((mem_columnsInSpan M p.1.val available p.2.val).mpr ⟨hAvailable p, h⟩)
  have hFresh (p : Source) : p.2.val ∉ p.1.val :=
    fun h => hOut p (Submodule.subset_span ⟨p.2.val, h, rfl⟩)
  have hInsert (p : Source) : insert p.2.val p.1.val ∈ independentChoices M available (j + 1) := by
    have h := (mem_independentChoices M available j p.1.val).mp p.1.property
    apply (mem_independentChoices M available (j + 1) _).mpr
    refine ⟨Finset.insert_subset_iff.mpr ⟨hAvailable p, h.1⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (hFresh p), h.2.1]
    · rw [Finset.coe_insert]
      exact h.2.2.insert (hOut p)
  let encode (p : Source) : Target :=
    ⟨⟨insert p.2.val p.1.val, hInsert p⟩, ⟨p.2.val, Finset.mem_insert_self _ _⟩⟩
  let read (p : Target) : Finset U × U := (p.1.val.erase p.2.val, p.2.val)
  have hRead (p : Source) : read (encode p) = (p.1.val, p.2.val) := by
    simp [read, encode, Finset.erase_insert (hFresh p)]
  have hInjective : Function.Injective encode := by
    intro p q he
    have h := congrArg read he
    rw [hRead, hRead] at h
    have hpq : p.1 = q.1 := Subtype.ext (congrArg Prod.fst h)
    obtain ⟨p, a⟩ := p
    obtain ⟨q, b⟩ := q
    change p = q at hpq
    subst q
    have hab : a = b := Subtype.ext (congrArg Prod.snd h)
    subst b
    rfl
  have hOptions (s : Small) : available.card - bound ≤ Fintype.card (Options s) := by
    have hSub : columnsInSpan M s.val available ⊆ available :=
      fun i hi => ((mem_columnsInSpan M s.val available i).mp hi).1
    change _ ≤ Fintype.card ↥(available \ columnsInSpan M s.val available)
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hSub]
    exact Nat.sub_le_sub_left (hSpan s.val s.property) available.card
  have hTarget (s : ↥(independentChoices M available (j + 1))) : Fintype.card ↥s.val = j + 1 := by
    rw [Fintype.card_coe]
    exact ((mem_independentChoices M available (j + 1) s.val).mp s.property).2.1
  calc
    _ = ∑ _s : Small, (available.card - bound) := by simp [Small]
    _ ≤ ∑ s : Small, Fintype.card (Options s) := Finset.sum_le_sum (fun s _ => hOptions s)
    _ = Fintype.card Source := Fintype.card_sigma.symm
    _ ≤ Fintype.card Target := Fintype.card_le_of_injective encode hInjective
    _ = ∑ s : ↥(independentChoices M available (j + 1)), Fintype.card ↥s.val := Fintype.card_sigma
    _ = _ := by simp [hTarget]

/-- Lower bound counting independent choices of two, three and four
indices among m available columns over a field of cardinality q. -/
def independentSetLowerBound (q m : ℕ) : ℕ :=
  m.choose 2 + (m.choose 2 * (m - q)) / 3 + (m.choose 2 * (m - q) * (m - q ^ 2)) / 12

theorem exists_independent_choices [Fintype F] (M : Matrix U U F) (hSymm : Mᵀ = M)
    (d : F) (hd : d ≠ 0) (hDiag : ∀ i, M i i = d) (hTwo : (2 : F) ≠ 0)
    (hPair : ∀ {i j : U}, i ≠ j → LinearIndepOn F M.col ({i, j} : Set U)) (available : Finset U) :
    ∃ choices : Finset (Finset U),
      independentSetLowerBound (Fintype.card F) available.card ≤ choices.card ∧
        ∀ s ∈ choices, s ⊆ available ∧ LinearIndepOn F M.col (s : Set U) := by
  classical
  let choices := independentChoices M available
  let m := available.card
  let q := Fintype.card F
  have hPairs : choices 2 = available.powersetCard 2 := by
    ext s
    rw [mem_independentChoices, Finset.mem_powersetCard]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h.2
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hPair hab
  have hCount2 : (choices 2).card = m.choose 2 := by rw [hPairs, Finset.card_powersetCard]
  have hSpans {j : ℕ} (hj : 0 < j) {s : Finset U} (hs : s ∈ choices j) :
      (columnsInSpan M s available).card ≤ q ^ (j - 1) := by
    have hsSize := ((mem_independentChoices M available j s).mp hs).2.1
    have hNonempty : s.Nonempty := Finset.card_pos.mp (hsSize ▸ hj)
    simpa only [hsSize] using
      card_columns_in_span_le M hSymm d hd hDiag hTwo (fun h => hPair h) s available hNonempty
  have hStep2 : m.choose 2 * (m - q) ≤ (choices 3).card * 3 := by
    rw [← hCount2]
    exact card_independentChoices_mul_le_succ M available 2 q
      (fun s hs => by simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one] using hSpans (by decide) hs)
  have hStep3 : (choices 3).card * (m - q ^ 2) ≤ (choices 4).card * 4 :=
    card_independentChoices_mul_le_succ M available 3 (q ^ 2) (fun s hs => hSpans (by decide) hs)
  have hCount3 : (m.choose 2 * (m - q)) / 3 ≤ (choices 3).card :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm 3] using hStep2)
  have hCount4 : (m.choose 2 * (m - q) * (m - q ^ 2)) / 12 ≤ (choices 4).card := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ (choices 3).card * 3 * (m - q ^ 2) := Nat.mul_le_mul_right _ hStep2
      _ = 3 * ((choices 3).card * (m - q ^ 2)) := by ac_rfl
      _ ≤ 3 * ((choices 4).card * 4) := Nat.mul_le_mul_left _ hStep3
      _ = _ := by ring
  have hDisjoint {i j : ℕ} (hne : i ≠ j) : Disjoint (choices i) (choices j) := by
    refine Finset.disjoint_left.mpr (fun {s} hi hj => ?_)
    exact hne (((mem_independentChoices M available i s).mp hi).2.1.symm.trans
      ((mem_independentChoices M available j s).mp hj).2.1)
  have hDisjointUnion : Disjoint (choices 2 ∪ choices 3) (choices 4) :=
    Finset.disjoint_union_left.mpr ⟨hDisjoint (by decide), hDisjoint (by decide)⟩
  refine ⟨choices 2 ∪ choices 3 ∪ choices 4, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hDisjointUnion, Finset.card_union_of_disjoint (hDisjoint (by decide))]
    exact Nat.add_le_add (Nat.add_le_add hCount2.ge hCount3) hCount4
  · intro s hs
    have hWitness : ∃ j, s ∈ choices j := by
      rcases Finset.mem_union.mp hs with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨j, hj⟩ := hWitness
    have h := (mem_independentChoices M available j s).mp hj
    exact ⟨h.1, h.2.2⟩

end CountingIndependentSets

end

end FloodAsymmetryColumnSpan
end

section

/-!
# Counting completions by spanning columns of a Schur complement

Recording spanning columns of a symmetric matrix determines it. In a
fixed rooted frame and pairing section, a column can be specified by its
ten residual neighbours.
-/

namespace FloodAsymmetrySchurCount

open Finset Matrix Module
open FloodAsymmetryColumnSpan (independentSetLowerBound exists_independent_choices)
open FloodGraphFoundation FloodAsymmetryCount FloodAsymmetryRootCount FloodAsymmetryRootFrame
open scoped BigOperators

noncomputable section

section SymmetricMatrices

variable {F U : Type*} [Field F] [Fintype U] [DecidableEq U]

private theorem exists_spanning_columns (M : Matrix U U F) (k : ℕ)
    (hRank : M.rank ≤ k) (hSize : k ≤ Fintype.card U) :
    ∃ p : Finset U, p.card = k ∧
      Submodule.span F (M.col '' (p : Set U)) = Submodule.span F (Set.range M.col) := by
  classical
  obtain ⟨b, hB, hCard, hBasis, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F (Set.range M.col)
  let index (v : ↥b) : U := (hB v.property).choose
  let q := b.attach.image index
  have hSelected (v : ↥b) : M.col (index v) = v.val := (hB v.property).choose_spec
  have hImage : M.col '' (q : Set U) = (b : Set (U → F)) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨v, _, he⟩ := Finset.mem_image.mp (show i ∈ q from hi)
      exact (he ▸ hSelected v).symm ▸ v.property
    · intro hx
      let v : ↥b := ⟨x, hx⟩
      exact ⟨index v, Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩, hSelected v⟩
  have hQ : q.card ≤ k := by
    calc
      _ ≤ b.attach.card := Finset.card_image_le
      _ = M.rank := by rw [Finset.card_attach, hCard, Matrix.rank_eq_finrank_span_cols]
      _ ≤ k := hRank
  obtain ⟨p, hSub, _, hp⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ q) hQ
    (by simpa using hSize)
  refine ⟨p, hp, le_antisymm (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact Set.mem_range_self i
  · rw [← hBasis, ← hImage]
    exact Submodule.span_mono (Set.image_mono hSub)

/-- A symmetric matrix has a nonsingular principal submatrix of its full rank. -/
theorem exists_nonsingular_principal (M : Matrix U U F) (hM : Mᵀ = M) :
    ∃ p : Finset U, p.card = M.rank ∧
      IsUnit (M.submatrix (Subtype.val : ↥p → U) (Subtype.val : ↥p → U)) := by
  obtain ⟨p, hp, hSpan⟩ := exists_spanning_columns M M.rank le_rfl (Matrix.rank_le_card_width M)
  let f : ↥p → U := Subtype.val
  have hImage : Set.range (M.submatrix id f).col = M.col '' (p : Set U) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hCols : (M.submatrix id f).rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, hImage, hSpan, ← Matrix.rank_eq_finrank_span_cols]
  have hLow := FloodAsymmetryKernelLift.symmetric_principal_rank_bound M hM f
  rw [hCols] at hLow
  let B := M.submatrix f f
  have hRank : B.rank = Fintype.card ↥p := by
    apply le_antisymm (Matrix.rank_le_card_width B)
    rw [Fintype.card_coe, hp]
    change 2 * M.rank ≤ M.rank + B.rank at hLow
    omega
  have hSurj : Function.Surjective B.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hRank, Module.finrank_pi]
  exact ⟨p, hp, Matrix.mulVec_surjective_iff_isUnit.mp hSurj⟩

omit [DecidableEq U] in
private theorem eq_zero_of_spanning_columns_restrict_zero
    (M : Matrix U U F) (hSymm : Mᵀ = M) (p : Finset U)
    (hSpan : Submodule.span F (M.col '' (p : Set U)) = Submodule.span F (Set.range M.col))
    {y : U → F} (hy : y ∈ Submodule.span F (Set.range M.col))
    (hZero : ∀ i ∈ p, y i = 0) : y = 0 := by
  rw [← Matrix.range_mulVecLin] at hy
  obtain ⟨x, rfl⟩ := hy
  let f : (U → F) →ₗ[F] F :=
    { toFun := fun v => v ⬝ᵥ x
      map_add' := fun a b => add_dotProduct a b x
      map_smul' := fun a b => smul_dotProduct a b x }
  have hEval (i : U) : f (M.col i) = M.mulVecLin x i := by
    change (Mᵀ *ᵥ x) i = (M *ᵥ x) i
    rw [hSymm]
  have hVanishing : Submodule.span F (M.col '' (p : Set U)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr ((hEval i).trans (hZero i hi))
  rw [hSpan] at hVanishing
  funext i
  exact (hEval i).symm.trans (LinearMap.mem_ker.mp
    (hVanishing (Submodule.subset_span (Set.mem_range_self i))))

omit [DecidableEq U] in
/-- The same spanning columns of two symmetric matrices determine the
same entries everywhere. -/
theorem eq_of_spanning_columns (M N : Matrix U U F)
    (hM : Mᵀ = M) (hN : Nᵀ = N) (p : Finset U)
    (hSpanM : Submodule.span F (M.col '' (p : Set U)) = Submodule.span F (Set.range M.col))
    (hSpanN : Submodule.span F (N.col '' (p : Set U)) = Submodule.span F (Set.range N.col))
    (hCols : ∀ j ∈ p, M.col j = N.col j) : M = N := by
  have hImage : M.col '' (p : Set U) = N.col '' (p : Set U) :=
    Set.image_congr (fun i hi => hCols i hi)
  have hRange : Submodule.span F (Set.range N.col) = Submodule.span F (Set.range M.col) := by
    rw [← hSpanN, ← hImage, hSpanM]
  ext i j
  have hDiff : M.col j - N.col j ∈ Submodule.span F (Set.range M.col) := by
    apply Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self j))
    rw [← hRange]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hZero := eq_zero_of_spanning_columns_restrict_zero M hM p hSpanM hDiff (by
    intro u hu
    have hm : M u j = M j u := (congrFun (congrFun hM u) j).symm
    have hn : N u j = N j u := (congrFun (congrFun hN u) j).symm
    change M u j - N u j = 0
    rw [hm, hn]
    exact sub_eq_zero.mpr (congrFun (hCols u hu) j))
  exact congrFun (sub_eq_zero.mp hZero) i

private def spanningPositions (M : Matrix U U F) (k : ℕ) : Finset (Finset U) := by
  classical
  exact (univ.powersetCard k).filter (fun p =>
    Submodule.span F (M.col '' (p : Set U)) = Submodule.span F (Set.range M.col))

omit [DecidableEq U] in
private theorem mem_spanningPositions (M : Matrix U U F) (k : ℕ) (p : Finset U) :
    p ∈ spanningPositions M k ↔ p.card = k ∧
      Submodule.span F (M.col '' (p : Set U)) = Submodule.span F (Set.range M.col) := by
  simp [spanningPositions, Finset.mem_powersetCard]

/-- Each independent choice outside a fixed spanning set can be the outside
part of a different spanning set of the same size. -/
private theorem card_le_spanningPositions_of_independent_choices (M : Matrix U U F)
    (k : ℕ) (hRank : M.rank ≤ k) (p : Finset U) (hP : p ∈ spanningPositions M k)
    (choices : Finset (Finset U))
    (hChoices : ∀ q ∈ choices, q ⊆ univ \ p ∧ LinearIndepOn F M.col (q : Set U)) :
    choices.card ≤ (spanningPositions M k).card := by
  classical
  obtain ⟨hp, hSpan⟩ := (mem_spanningPositions M k p).mp hP
  have hSelect (q : ↥choices) : ∃ s ∈ spanningPositions M k, s \ p = q.val := by
    obtain ⟨hOutside, hIndep⟩ := hChoices q.val q.property
    let t := p ∪ q.val
    have hSub : (q.val : Set U) ⊆ (t : Set U) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    let B := hIndep.extend hSub
    let b := (Set.toFinite B).toFinset
    have hB : (b : Set U) = B := Set.Finite.coe_toFinset _
    have hbT : b ⊆ t := by
      apply Finset.coe_subset.mp
      rw [hB]
      exact hIndep.extend_subset hSub
    have hqB : q.val ⊆ b := by
      apply Finset.coe_subset.mp
      rw [hB]
      exact hIndep.subset_extend hSub
    have hBSpan : Submodule.span F (M.col '' (b : Set U)) = Submodule.span F (Set.range M.col) := by
      rw [hB, hIndep.span_image_extend_eq_span_image hSub]
      refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
      rw [← hSpan]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    have hIB : LinearIndependent F (fun i : ↥b => M.col i.val) := by
      change LinearIndepOn F M.col (b : Set U)
      rw [hB]
      exact hIndep.linearIndepOn_extend hSub
    have hRange : Set.range (fun i : ↥b => M.col i.val) = M.col '' (b : Set U) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have hbCard : b.card = M.rank := by
      rw [← Fintype.card_coe, ← finrank_span_eq_card hIB, hRange, hBSpan,
        Matrix.rank_eq_finrank_span_cols]
    have htCard : k ≤ t.card := hp ▸ Finset.card_le_card (show p ⊆ t from Finset.subset_union_left)
    obtain ⟨s, hbs, hst, hs⟩ := Finset.exists_subsuperset_card_eq hbT
      (hbCard.le.trans hRank) htCard
    refine ⟨s, (mem_spanningPositions M k s).mpr ⟨hs, ?_⟩, ?_⟩
    · refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
      rw [← hBSpan]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hbs))
    · ext a
      rw [Finset.mem_sdiff]
      exact ⟨fun ha => (Finset.mem_union.mp (hst ha.1)).resolve_left ha.2,
        fun ha => ⟨hbs (hqB ha), (Finset.mem_sdiff.mp (hOutside ha)).2⟩⟩
  let encode (q : ↥choices) : ↥(spanningPositions M k) := ⟨(hSelect q).choose, (hSelect q).choose_spec.1⟩
  have hInjective : Function.Injective encode := by
    intro q q' he
    apply Subtype.ext
    have h := congrArg (fun s : ↥(spanningPositions M k) => s.val \ p) he
    exact (hSelect q).choose_spec.2.symm.trans (h.trans (hSelect q').choose_spec.2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode hInjective

private theorem card_spanningPositions_ge_of_independent_pairs (M : Matrix U U F)
    (k : ℕ) (hRank : M.rank ≤ k) (hSize : k ≤ Fintype.card U)
    (hPair : ∀ {u v : U}, u ≠ v → LinearIndepOn F M.col ({u, v} : Set U)) :
    (Fintype.card U - k).choose 2 ≤ (spanningPositions M k).card := by
  classical
  obtain ⟨p, hp, hSpan⟩ := exists_spanning_columns M k hRank hSize
  have hp' := (mem_spanningPositions M k p).mpr ⟨hp, hSpan⟩
  have h := card_le_spanningPositions_of_independent_choices M k hRank p hp'
    ((univ \ p).powersetCard 2) (fun q hq => by
      obtain ⟨hOut, hCard⟩ := Finset.mem_powersetCard.mp hq
      refine ⟨hOut, ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCard
      simpa only [Finset.coe_insert, Finset.coe_singleton] using hPair huv)
  simpa only [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ p),
    Finset.card_univ, hp] using h

private theorem card_spanningPositions_ge_of_small_independent_sets [Fintype F]
    (M : Matrix U U F) (hSymm : Mᵀ = M) (d : F) (hd : d ≠ 0) (hDiag : ∀ i, M i i = d)
    (hTwo : (2 : F) ≠ 0) (hPair : ∀ {i j : U}, i ≠ j → LinearIndepOn F M.col ({i, j} : Set U))
    (k : ℕ) (hRank : M.rank ≤ k) (hSize : k ≤ Fintype.card U) :
    independentSetLowerBound (Fintype.card F) (Fintype.card U - k) ≤ (spanningPositions M k).card := by
  classical
  obtain ⟨p, hp, hSpan⟩ := exists_spanning_columns M k hRank hSize
  obtain ⟨choices, hCard, hChoices⟩ :=
    exists_independent_choices M hSymm d hd hDiag hTwo (fun h => hPair h) (univ \ p)
  have h := card_le_spanningPositions_of_independent_choices M k hRank p
    ((mem_spanningPositions M k p).mpr ⟨hp, hSpan⟩) choices hChoices
  simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_univ, hp] using hCard.trans h

/-- Recording every spanning choice counts each matrix at least as many
times as the guaranteed lower bound on these choices. -/
private theorem card_mul_le_of_spanning_column_records
    {Γ R : Type*} [Fintype Γ] [DecidableEq R] (matrix : Γ → Matrix U U F)
    (observe : Γ → U → R) (k cap copies : ℕ)
    (hCount : ∀ g, copies ≤ (spanningPositions (matrix g) k).card)
    (hSymm : ∀ g, (matrix g)ᵀ = matrix g) (hInjective : Function.Injective matrix)
    (hObserve : ∀ g h u, observe g u = observe h u → (matrix g).col u = (matrix h).col u)
    (hCap : ∀ u, ((univ : Finset Γ).image (fun g => observe g u)).card ≤ cap) :
    Fintype.card Γ * copies ≤ (Fintype.card U).choose k * cap ^ k := by
  classical
  let Positions := ↥((univ : Finset U).powersetCard k)
  let Obs (u : U) := ↥((univ : Finset Γ).image (fun g => observe g u))
  let Pick := Σ g : Γ, ↥(spanningPositions (matrix g) k)
  let position (s : Pick) : Positions := ⟨s.2.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, ((mem_spanningPositions _ _ _).mp s.2.property).1⟩⟩
  let Rec := Σ p : Positions, ∀ i : ↥p.val, Obs i.val
  let encode (s : Pick) : Rec :=
    ⟨position s, fun i => ⟨observe s.1 i.val, Finset.mem_image.mpr ⟨s.1, Finset.mem_univ _, rfl⟩⟩⟩
  let value (s : Rec) (u : U) : Option R :=
    if h : u ∈ s.1.val then some (s.2 ⟨u, h⟩).val else none
  have hEnc : Function.Injective encode := by
    intro g h he
    have hp : position g = position h := congrArg Sigma.fst he
    have hGraph : g.1 = h.1 := by
      apply hInjective
      refine eq_of_spanning_columns (matrix g.1) (matrix h.1) (hSymm g.1) (hSymm h.1)
        (position g).val ((mem_spanningPositions _ _ _).mp g.2.property).2 ?_ ?_
      · rw [hp]
        exact ((mem_spanningPositions _ _ _).mp h.2.property).2
      · intro u hu
        apply hObserve
        have hu' : u ∈ (position h).val := hp ▸ hu
        have hValue := congrArg (fun s : Rec => value s u) he
        simpa only [value, encode, dif_pos hu, dif_pos hu', Option.some.injEq] using hValue
    obtain ⟨g, p⟩ := g
    obtain ⟨h, q⟩ := h
    change g = h at hGraph
    subst h
    have hpq : p = q := Subtype.ext (congrArg (fun s : Positions => s.val) hp)
    subst q
    rfl
  calc
    _ = ∑ _g : Γ, copies := by simp
    _ ≤ ∑ g : Γ, Fintype.card ↥(spanningPositions (matrix g) k) :=
      Finset.sum_le_sum (fun g _ => by simpa only [Fintype.card_coe] using hCount g)
    _ = Fintype.card Pick := Fintype.card_sigma.symm
    _ ≤ Fintype.card Rec := Fintype.card_le_of_injective encode hEnc
    _ = ∑ p : Positions, ∏ i : ↥p.val, Fintype.card (Obs i.val) := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_pi]
    _ ≤ ∑ p : Positions, cap ^ k := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      have hp := (Finset.mem_powersetCard.mp p.property).2
      calc
        _ ≤ ∏ _ : ↥p.val, cap := Finset.prod_le_prod' (fun i _ => by
          rw [Fintype.card_coe]
          exact hCap i.val)
        _ = _ := by simp [hp]
    _ = _ := by
      simp [Positions, Finset.card_powersetCard]

private theorem one_le_card_spanningPositions (M : Matrix U U F) (k : ℕ)
    (hRank : M.rank ≤ k) (hSize : k ≤ Fintype.card U) : 1 ≤ (spanningPositions M k).card := by
  obtain ⟨p, hp, hSpan⟩ := exists_spanning_columns M k hRank hSize
  exact Finset.card_pos.mpr ⟨p, (mem_spanningPositions M k p).mpr ⟨hp, hSpan⟩⟩

end SymmetricMatrices

section RootedMatrices

open FloodAsymmetrySharedTriangles (gram gram_entry gram_transpose seidel seidel_rank_eq_gram_rank)
open FloodAsymmetryExteriorOperator (fanGram fanContacts exteriorSchur)

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

local notation "𝔽" => FloodAsymmetrySharedTriangles.K

/-- The Seidel rank is preserved by graph isomorphisms. -/
theorem seidel_rank_eq_of_iso {G H : SimpleGraph V} (e : G ≃g H) :
    (seidel G).rank = (seidel H).rank := by
  have hGram : (gram G).reindex e.toEquiv e.toEquiv = gram H := by
    ext u v
    obtain ⟨a, rfl⟩ := e.toEquiv.surjective u
    obtain ⟨b, rfl⟩ := e.toEquiv.surjective v
    change gram G (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b)) =
      gram H (e.toEquiv a) (e.toEquiv b)
    have heq : e.toEquiv a = e.toEquiv b ↔ a = b := e.toEquiv.injective.eq_iff
    have hAdj : H.Adj (e.toEquiv a) (e.toEquiv b) ↔ G.Adj a b := e.map_adj_iff
    simp only [Equiv.symm_apply_apply, gram_entry, heq, hAdj]
  rw [seidel_rank_eq_gram_rank G, seidel_rank_eq_gram_rank H, ← hGram, Matrix.rank_reindex]

/-- Seidel rank as a function of the isomorphism class. -/
def classSeidelRank (c : FloodAsymmetryClassCount.Classes V) : ℕ :=
  Quotient.lift (fun G : FloodAsymmetryClassCount.AsymmetricSRG V => (seidel G.val).rank)
    (fun _ _ h => by
      obtain ⟨e⟩ := h
      exact seidel_rank_eq_of_iso e) c

@[simp] theorem classSeidelRank_mk (G : FloodAsymmetryClassCount.AsymmetricSRG V) :
    classSeidelRank (Quotient.mk (FloodAsymmetryClassCount.isoSetoid V) G) = (seidel G.val).rank :=
  rfl

/-- A bound on cumulative ranks also bounds each individual rank below it. -/
theorem card_exact_rank_le_card_bounded_rank {r s : ℕ} (h : r ≤ s) :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c = r} ≤
      Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ s} :=
  Nat.card_le_card_of_injective (fun c => ⟨c.val, c.property.trans_le h⟩) (fun _ _ he =>
    Subtype.ext (congrArg (fun c : {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ s} =>
      c.val) he))

variable (K : SimpleGraph V) (z : V)

private abbrev Outer := ↥(exterior K z)
private abbrev Codes := ∀ a : ↥(K.neighborFinset z), FloodAsymmetryPairings.Pairing ↥(fanFiber K z a.val)
private abbrev Section (d : Codes K z) := {G : Completion K z // pairingCode K z G = d}

local instance sectionFintype (d : Codes K z) : Fintype (Section K z d) :=
  Fintype.ofFinite _

private def schurAt (M : Matrix V V 𝔽) (fan outer : Finset V) :
    Matrix ↥outer ↥outer 𝔽 :=
  let D : Matrix ↥fan ↥fan 𝔽 := M.submatrix Subtype.val Subtype.val
  let C : Matrix ↥fan ↥outer 𝔽 := M.submatrix Subtype.val Subtype.val
  M.submatrix Subtype.val Subtype.val - Cᵀ * (D⁻¹ * C)

private def rootedSchur (G : Completion K z) : Matrix (Outer K z) (Outer K z) 𝔽 :=
  schurAt (gram G.val) (K.neighborFinset z) (exterior K z)

private def correction : Matrix (Outer K z) (Outer K z) 𝔽 :=
  (fanContacts K z)ᵀ * ((fanGram K z)⁻¹ * fanContacts K z)

private theorem rootedSchur_eq (G : Completion K z) :
    rootedSchur K z G = (gram G.val).submatrix Subtype.val Subtype.val - correction K z := by
  have hEntry (i : ↥(K.neighborFinset z)) (j : V) : gram G.val i.val j = gram K i.val j := by
    have hi : K.Adj z i.val := (SimpleGraph.mem_neighborFinset K z i.val).mp i.property
    simp only [gram_entry, G.property.2 i.val j (Or.inr (Or.inr (Or.inl hi)))]
  have hD : (gram G.val).submatrix
      (Subtype.val : ↥(K.neighborFinset z) → V) (Subtype.val : ↥(K.neighborFinset z) → V) =
        fanGram K z := by
    ext i j
    exact hEntry i j.val
  have hC : (gram G.val).submatrix
      (Subtype.val : ↥(K.neighborFinset z) → V) (Subtype.val : Outer K z → V) =
        fanContacts K z := by
    ext i j
    exact hEntry i j.val
  dsimp only [rootedSchur, schurAt, correction]
  rw [hD, hC]

private theorem rootedSchur_symm (G : Completion K z) :
    (rootedSchur K z G)ᵀ = rootedSchur K z G := by
  have hD : (fanGram K z)ᵀ = fanGram K z := by rw [fanGram, transpose_submatrix, gram_transpose]
  rw [rootedSchur_eq]
  simp only [correction, transpose_sub, transpose_submatrix, gram_transpose, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hD, Matrix.mul_assoc]

private theorem rootedSchur_rank_le (G : Completion K z) :
    14 + (rootedSchur K z G).rank ≤ (seidel G.val).rank := by
  have hFan : G.val.neighborFinset z = K.neighborFinset z := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, G.property.2 z y (Or.inl rfl)]
  have hOuter : exterior G.val z = exterior K z := by simp only [exterior, hFan]
  let bound (fan outer : Finset V) : Prop := 14 + (schurAt (gram G.val) fan outer).rank ≤ (seidel G.val).rank
  have hOriginal : bound (G.val.neighborFinset z) (exterior G.val z) :=
    FloodAsymmetryExteriorOperator.exteriorSchur_rank_le G.val z G.property.1
  exact (congrArg₂ bound hFan hOuter).mp hOriginal

private theorem rootedSchur_independent_pair (G : Completion K z) {u v : Outer K z} (huv : u ≠ v) :
    LinearIndepOn 𝔽 (rootedSchur K z G).col ({u, v} : Set (Outer K z)) := by
  have hFan : G.val.neighborFinset z = K.neighborFinset z := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, G.property.2 z y (Or.inl rfl)]
  have hOuter : exterior G.val z = exterior K z := by simp only [exterior, hFan]
  let independent (fan outer : Finset V) : Prop :=
    ∀ a b : ↥outer, a ≠ b → LinearIndepOn 𝔽 (schurAt (gram G.val) fan outer).col ({a, b} : Set ↥outer)
  have hOriginal : independent (G.val.neighborFinset z) (exterior G.val z) :=
    fun _ _ hab => FloodAsymmetryExteriorOperator.exteriorSchur_independent_pair G.val z G.property.1 hab
  exact (congrArg₂ independent hFan hOuter).mp hOriginal u v huv

private theorem rootedSchur_apply_self (hK : K.IsSRGWith 99 14 1 2)
    (G : Completion K z) (x : Outer K z) : rootedSchur K z G x x = -1 := by
  have h := FloodAsymmetryExteriorOperator.exteriorSchur_apply_self K z hK x
  change gram K x.val x.val - correction K z x x = -1 at h
  rw [rootedSchur_eq]
  change gram G.val x.val x.val - correction K z x x = -1
  simpa [gram_entry] using h

private theorem rootedSchur_injective : Function.Injective (rootedSchur K z) := by
  intro G H he
  have hExteriorGram : ((gram G.val).submatrix Subtype.val Subtype.val :
      Matrix (Outer K z) (Outer K z) 𝔽) =
      (gram H.val).submatrix Subtype.val Subtype.val := by
    rw [rootedSchur_eq, rootedSchur_eq] at he
    have h := congrArg (fun M : Matrix (Outer K z) (Outer K z) 𝔽 => M + correction K z) he
    simpa only [sub_add_cancel] using h
  apply Subtype.ext
  ext u v
  by_cases hNear : z = u ∨ z = v ∨ K.Adj z u ∨ K.Adj z v
  · exact (G.property.2 u v hNear).symm.trans (H.property.2 u v hNear)
  have hOutU : u ∈ exterior K z :=
    (mem_exterior K).mpr ⟨fun h => hNear (Or.inl h), fun h => hNear (Or.inr (Or.inr (Or.inl h)))⟩
  have hOutV : v ∈ exterior K z :=
    (mem_exterior K).mpr ⟨fun h => hNear (Or.inr (Or.inl h)), fun h => hNear (Or.inr (Or.inr (Or.inr h)))⟩
  by_cases huv : u = v
  · subst v
    simp
  have hEntry := congrFun (congrFun hExteriorGram ⟨u, hOutU⟩) ⟨v, hOutV⟩
  change gram G.val u v = gram H.val u v at hEntry
  rw [gram_entry, gram_entry, if_neg huv, if_neg huv] at hEntry
  have h34 : (3 : 𝔽) ≠ 4 := by decide
  by_cases hG : G.val.Adj u v <;> by_cases hH : H.val.Adj u v <;>
    simp_all [Ne.symm h34]

private def residualRow (G : Completion K z) (x : Outer K z) : Finset V :=
  residualNeighbors G.val z x.val

private theorem residualRow_subset (G : Completion K z) (x : Outer K z) :
    residualRow K z G x ⊆ exterior K z := by
  intro y hy
  obtain ⟨hxy, hzy, _⟩ := (mem_residualNeighbors G.val).mp hy
  have hx := exterior_of_completion K z G x
  exact exterior_mem_of_completion K z G (fun he => hx.2 (he ▸ hxy.symm)) hzy

private theorem column_eq_of_residualRow_eq (G H : Completion K z)
    (hMatching : pairingCode K z G = pairingCode K z H) (x : Outer K z)
    (hRow : residualRow K z G x = residualRow K z H x) :
    (rootedSchur K z G).col x = (rootedSchur K z H).col x := by
  ext y
  have hxG := exterior_of_completion K z G x
  have hyG := exterior_of_completion K z G y
  have hyH := exterior_of_completion K z H y
  have hAdj : G.val.Adj x.val y.val ↔ H.val.Adj x.val y.val := by
    by_cases hd : Disjoint (commons G.val z x.val) (commons G.val z y.val)
    · have hdH : Disjoint (commons H.val z x.val) (commons H.val z y.val) := by
        rw [← commons_eq_of_agreeNearRoot K H.val z H.property.2 x.val,
          ← commons_eq_of_agreeNearRoot K H.val z H.property.2 y.val,
          commons_eq_of_agreeNearRoot K G.val z G.property.2 x.val,
          commons_eq_of_agreeNearRoot K G.val z G.property.2 y.val]
        exact hd
      have hMemG : y.val ∈ residualRow K z G x ↔ G.val.Adj x.val y.val := by
        simp [residualRow, mem_residualNeighbors, hyG.2, hd]
      have hMemH : y.val ∈ residualRow K z H x ↔ H.val.Adj x.val y.val := by
        simp [residualRow, mem_residualNeighbors, hyH.2, hdH]
      rw [← hMemG, ← hMemH, hRow]
    · exact shared_edges_agree K z G H hMatching x.val y.val hxG.1 hxG.2 hyG.1 hyG.2 hd
  have hReverse : G.val.Adj y.val x.val ↔ H.val.Adj y.val x.val :=
    (G.val.adj_comm y.val x.val).trans (hAdj.trans (H.val.adj_comm x.val y.val))
  simp only [col_apply, rootedSchur_eq, Matrix.sub_apply, submatrix_apply, gram_entry, hReverse]

private theorem label_injOn_outer (hK : K.IsSRGWith 99 14 1 2) :
    Set.InjOn (commons K z) (exterior K z : Set V) := by
  intro u hu v hv
  exact exterior_label_injective K hK z ((mem_exterior K).mp hu) ((mem_exterior K).mp hv)

private theorem local_residual_column_count (hK : K.IsSRGWith 99 14 1 2)
    (d : Codes K z) (x : Outer K z) :
    ((univ : Finset (Section K z d)).image (fun G => residualRow K z G.val x)).card ≤ 1317716 := by
  classical
  cases isEmpty_or_nonempty (Section K z d) with
  | inl hEmpty => simp
  | inr hNonempty =>
    obtain ⟨base⟩ := hNonempty
    let row (G : Section K z d) := residualRow K z G.val x
    let rows := (univ : Finset (Section K z d)).image row
    let labels (s : Finset V) := s.image (commons K z)
    let views := rows.image labels
    let degree (a : V) := ((row base).filter (fun y => a ∈ commons base.val.val z y)).card
    have hb := exterior_of_completion K z base.val x
    have hSum : (∑ a, degree a) = 20 :=
      sum_residual_label_degrees base.val.val base.val.property.1 hb.1 hb.2
    have hEight : 8 ≤ (univ.filter (fun a => degree a = 2)).card := by
      have h := eight_le_card_residual_double_labels base.val.val base.val.property.1 hb.1 hb.2
      exact h.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    have hSub (G : Section K z d) : row G ⊆ exterior K z := residualRow_subset K z G.val x
    have hLabelInj (G : Section K z d) :
        Set.InjOn (commons K z) (row G : Set V) :=
      (label_injOn_outer K z hK).mono (hSub G)
    have hView (v : Finset (Finset V)) (hv : v ∈ views) : ∃ G : Section K z d, v = labels (row G) := by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨G, rfl⟩
    have hSize (v : Finset (Finset V)) (hv : v ∈ views) : v.card = 10 := by
      obtain ⟨G, rfl⟩ := hView v hv
      have hg := exterior_of_completion K z G.val x
      change ((row G).image (commons K z)).card = 10
      rw [Finset.card_image_of_injOn (hLabelInj G)]
      exact residualNeighbors_card G.val.val G.val.property.1 hg.1 hg.2
    have hPairs (v : Finset (Finset V)) (hv : v ∈ views) (p : Finset V) (hp : p ∈ v) :
        p.card = 2 := by
      obtain ⟨G, rfl⟩ := hView v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      have hOut := (mem_exterior K).mp (hSub G hy)
      exact exterior_label_card K hK hOut.1 hOut.2
    have hDegree (G : Section K z d) (a : V) :
        ((row G).filter (fun y => a ∈ commons G.val.val z y)).card = degree a := by
      have hg := exterior_of_completion K z G.val x
      exact residual_label_degree_eq_of_shared_edges G.val.val base.val.val
        G.val.property.1 base.val.property.1 hg.1 hg.2
        (agree_of_reference G.val.property.2 base.val.property.2)
        (shared_edges_agree K z G.val base.val (G.property.trans base.property.symm)) a
    have hMultiplicity (v : Finset (Finset V)) (hv : v ∈ views) (a : V) :
        FloodAsymmetrySlotCode.rowMultiplicity v a = degree a := by
      obtain ⟨G, rfl⟩ := hView v hv
      simp only [FloodAsymmetrySlotCode.rowMultiplicity, labels, Finset.filter_image]
      rw [Finset.card_image_of_injOn ((hLabelInj G).mono (Finset.filter_subset _ _))]
      simp_rw [commons_eq_of_agreeNearRoot K G.val.val z G.val.property.2]
      exact hDegree G a
    have hRead : Set.InjOn labels (rows : Set (Finset V)) := by
      intro r hr s hs he
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp (show r ∈ rows from hr)
      obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp (show s ∈ rows from hs)
      exact (Finset.image_eq_image_iff_of_injOn (label_injOn_outer K z hK) (hSub G) (hSub H)).mp he
    obtain ⟨group, hGroup, small, hTwo, hSmall⟩ :=
      exists_fan_groups_of_exterior base.val.val base.val.property.1 hb.1 hb.2
    have hGroups (v : Finset (Finset V)) (hv : v ∈ views) (p : Finset V) (hp : p ∈ v)
        (a : V) (ha : a ∈ p) (b : V) (hb : b ∈ p) (hne : a ≠ b) : group a ≠ group b := by
      obtain ⟨G, rfl⟩ := hView v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      have hz := ((mem_exterior K).mp (hSub G hy)).1
      rw [commons_eq_of_agreeNearRoot K base.val.val z base.val.property.2 y] at ha hb
      obtain ⟨hza, hya⟩ := (mem_commons base.val.val).mp ha
      obtain ⟨hzb, hyb⟩ := (mem_commons base.val.val).mp hb
      intro hSame
      rcases (hGroup hza hzb).mp hSame with he | hAdj
      · exact hne he
      · exact hz (adjacent_common_unique base.val.val base.val.property.1 hAdj
          hza.symm hzb.symm hya.symm hyb.symm)
    have hBound := FloodAsymmetrySlotCode.residual_rows_card_le_of_small_groups
      views degree group small hSum hEight hSize hPairs hMultiplicity hGroups hTwo hSmall
    change rows.card ≤ 1317716

    rw [← Finset.card_image_of_injOn hRead]
    exact hBound

private theorem card_rooted_outer (hK : K.IsSRGWith 99 14 1 2) : Fintype.card (Outer K z) = 84 := by
  rw [Fintype.card_coe, exterior_card K z hK]

private theorem card_completion_family_mul_le_of_column_records (hK : K.IsSRGWith 99 14 1 2)
    {Γ : Type*} [Fintype Γ] (embed : Γ ↪ Completion K z)
    (k cap copies : ℕ) (hCap : 1317716 ≤ cap)
    (hCount : ∀ G : Γ, copies ≤ (spanningPositions (rootedSchur K z (embed G)) k).card) :
    Fintype.card Γ * copies ≤ 10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  classical
  let code (G : Γ) := pairingCode K z (embed G)
  let Fiber (d : Codes K z) := {G : Γ // code G = d}
  letI (d : Codes K z) : Fintype (Fiber d) := Fintype.ofFinite _
  have hSection (d : Codes K z) :
      Fintype.card (Fiber d) * copies ≤ (84 : ℕ).choose k * cap ^ k := by
    rw [← card_rooted_outer K z hK]
    refine card_mul_le_of_spanning_column_records
      (fun G : Fiber d => rootedSchur K z (embed G.val))
      (fun G : Fiber d => residualRow K z (embed G.val)) k cap copies
      (fun G => hCount G.val) (fun G => rootedSchur_symm K z (embed G.val))
      (fun _ _ h => Subtype.ext (embed.injective (rootedSchur_injective K z h))) ?_ ?_
    · intro G H x he
      exact column_eq_of_residualRow_eq K z (embed G.val) (embed H.val)
        (G.property.trans H.property.symm) x he
    · intro x
      have hSub : ((univ : Finset (Fiber d)).image (fun G => residualRow K z (embed G.val) x)) ⊆
          ((univ : Finset (Section K z d)).image (fun G => residualRow K z G.val x)) := by
        intro s hs
        obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_image.mpr ⟨⟨embed G.val, G.property⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hSub).trans ((local_residual_column_count K z hK d x).trans hCap)
  calc
    _ = (∑ d : Codes K z, Fintype.card (Fiber d)) * copies := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv code), Fintype.card_sigma]
    _ = ∑ d : Codes K z, Fintype.card (Fiber d) * copies := by rw [Finset.sum_mul]
    _ ≤ ∑ _d : Codes K z, ((84 : ℕ).choose k * cap ^ k) :=
      Finset.sum_le_sum (fun d _ => hSection d)
    _ = _ := by simp [card_pairing_codes K z hK]

private theorem card_completion_mul_le_of_column_records (hK : K.IsSRGWith 99 14 1 2)
    (k cap copies : ℕ) (hCap : 1317716 ≤ cap)
    (hCount : ∀ G : Completion K z, copies ≤ (spanningPositions (rootedSchur K z G) k).card) :
    Fintype.card (Completion K z) * copies ≤ 10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) :=
  card_completion_family_mul_le_of_column_records K z hK (Function.Embedding.refl _) k cap copies hCap hCount

/-- Record one spanning choice to bound the number of rooted completions. -/
theorem card_completion_le_of_seidel_with_column_cap (hK : K.IsSRGWith 99 14 1 2)
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : Completion K z, (seidel G.val).rank ≤ 14 + k) :
    Fintype.card (Completion K z) ≤ 10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  have hSize : k ≤ Fintype.card (Outer K z) := (card_rooted_outer K z hK).symm ▸ hk
  have hCount (G : Completion K z) : 1 ≤ (spanningPositions (rootedSchur K z G) k).card :=
    one_le_card_spanningPositions _ k
      (Nat.le_of_add_le_add_left ((rootedSchur_rank_le K z G).trans (hRank G))) hSize
  simpa only [mul_one] using card_completion_mul_le_of_column_records K z hK k cap 1 hCap hCount

/-- Count the records of each rooted completion with the multiplicity forced
by independent pairs of columns outside a spanning choice. -/
theorem card_completion_mul_le_of_seidel_with_independent_pairs (hK : K.IsSRGWith 99 14 1 2)
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : Completion K z, (seidel G.val).rank ≤ 14 + k) :
    Fintype.card (Completion K z) * ((84 : ℕ) - k).choose 2 ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  have hSize : k ≤ Fintype.card (Outer K z) := (card_rooted_outer K z hK).symm ▸ hk
  refine card_completion_mul_le_of_column_records K z hK k cap _ hCap (fun G => ?_)
  rw [← card_rooted_outer K z hK]
  exact card_spanningPositions_ge_of_independent_pairs _ k
    (Nat.le_of_add_le_add_left ((rootedSchur_rank_le K z G).trans (hRank G))) hSize
    (fun huv => rootedSchur_independent_pair K z G huv)

private theorem rootedSchur_card_spanningPositions_ge (hK : K.IsSRGWith 99 14 1 2)
    (k : ℕ) (hk : k ≤ 84) (G : Completion K z) (hRank : (seidel G.val).rank ≤ 14 + k) :
    independentSetLowerBound 7 (84 - k) ≤ (spanningPositions (rootedSchur K z G) k).card := by
  have hSize : k ≤ Fintype.card (Outer K z) := (card_rooted_outer K z hK).symm ▸ hk
  have hField : Fintype.card 𝔽 = 7 := ZMod.card 7
  have h := card_spanningPositions_ge_of_small_independent_sets (rootedSchur K z G)
    (rootedSchur_symm K z G) (-1) (by decide) (rootedSchur_apply_self K z hK G)
    (by decide) (fun h => rootedSchur_independent_pair K z G h) k
    (Nat.le_of_add_le_add_left ((rootedSchur_rank_le K z G).trans hRank)) hSize
  simpa only [hField, card_rooted_outer K z hK] using h

/-- Use independent choices of up to four exterior columns to count records. -/
theorem card_completion_mul_le_of_seidel_with_small_independent_sets (hK : K.IsSRGWith 99 14 1 2)
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : Completion K z, (seidel G.val).rank ≤ 14 + k) :
    Fintype.card (Completion K z) * independentSetLowerBound 7 (84 - k) ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) :=
  card_completion_mul_le_of_column_records K z hK k cap _ hCap
    (fun G => rootedSchur_card_spanningPositions_ge K z hK k hk G (hRank G))

theorem card_completion_le_of_seidel_and_column_bound (hK : K.IsSRGWith 99 14 1 2)
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1447982 ≤ cap)
    (hRank : ∀ G : Completion K z, (seidel G.val).rank ≤ 14 + k) :
    Fintype.card (Completion K z) ≤ 10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) :=
  card_completion_le_of_seidel_with_column_cap K z hK k cap hk
    ((show 1317716 ≤ 1447982 by decide).trans hCap) hRank

theorem card_completion_le_of_seidel_bound (hK : K.IsSRGWith 99 14 1 2)
    (k : ℕ) (hk : k ≤ 84) (hRank : ∀ G : Completion K z, (seidel G.val).rank ≤ 14 + k) :
    Fintype.card (Completion K z) ≤ 10395 ^ 14 * ((84 : ℕ).choose k * 2557535 ^ k) :=
  card_completion_le_of_seidel_and_column_bound K z hK k 2557535 hk (by norm_num) hRank

/-- Apply the rooted count with its column bound to isomorphism classes. -/
theorem card_classes_mul_le_of_seidel_with_column_cap (V : Type*) [Fintype V] [DecidableEq V]
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 14 + k) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880 ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) :=
  FloodAsymmetryClassCount.card_classes_mul_le_of_completion_cap V _
    (fun H a hH => card_completion_le_of_seidel_with_column_cap H a hH k cap hk hCap
      (fun G => hRank G.val G.property.1))

private theorem card_classes_mul_le_of_completion_mul_cap (V : Type*) [Fintype V] [DecidableEq V]
    (bound copies : ℕ) (hPos : 0 < copies)
    (hCap : ∀ (H : SimpleGraph V) (a : V), H.IsSRGWith 99 14 1 2 →
      Fintype.card (Completion H a) * copies ≤ bound) :
    (Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880) * copies ≤ bound := by
  have h := FloodAsymmetryClassCount.card_classes_mul_le_of_completion_cap V (bound / copies)
    (fun H a hH => (Nat.le_div_iff_mul_le hPos).mpr (hCap H a hH))
  exact (Nat.le_div_iff_mul_le hPos).mp h

/-- Include the guaranteed multiplicity of spanning records in the class count. -/
theorem card_classes_mul_le_of_seidel_with_independent_pairs (V : Type*) [Fintype V] [DecidableEq V]
    (k cap : ℕ) (hk : k ≤ 82) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 14 + k) :
    (Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880) * ((84 : ℕ) - k).choose 2 ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  have hPos : 0 < ((84 : ℕ) - k).choose 2 := Nat.choose_pos (by omega)
  exact card_classes_mul_le_of_completion_mul_cap V _ _ hPos
    (fun H a hH => card_completion_mul_le_of_seidel_with_independent_pairs H a hH k cap
      (by omega) hCap (fun G => hRank G.val G.property.1))

private theorem independentSetLowerBound_pos (k : ℕ) (hk : k ≤ 82) :
    0 < independentSetLowerBound 7 (84 - k) := by
  have hPairPos : 0 < ((84 : ℕ) - k).choose 2 := Nat.choose_pos (by omega)
  simp only [independentSetLowerBound]
  omega

/-- Count asymmetric classes with the multiplicity from small independent sets. -/
theorem card_classes_mul_le_of_seidel_with_small_independent_sets (V : Type*) [Fintype V] [DecidableEq V]
    (k cap : ℕ) (hk : k ≤ 82) (hCap : 1317716 ≤ cap)
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 14 + k) :
    (Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880) * independentSetLowerBound 7 (84 - k) ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  exact card_classes_mul_le_of_completion_mul_cap V _ _ (independentSetLowerBound_pos k hk)
    (fun H a hH => card_completion_mul_le_of_seidel_with_small_independent_sets H a hH k cap
      (by omega) hCap (fun G => hRank G.val G.property.1))

/-- Bound any collection of rank strata. The rank restriction applies to
the counted classes alone. -/
theorem card_selected_ranks_mul_le (V : Type*) [Fintype V] [DecidableEq V]
    (selected : ℕ → Prop) (k cap : ℕ) (hk : k ≤ 82) (hCap : 1317716 ≤ cap)
    (hRank : ∀ r, selected r → r ≤ 14 + k) :
    (Nat.card {c : FloodAsymmetryClassCount.Classes V // selected (classSeidelRank c)} * 63866880) *
      independentSetLowerBound 7 (84 - k) ≤ 10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) := by
  classical
  let copies := independentSetLowerBound 7 (84 - k)
  have hPos : 0 < copies := independentSetLowerBound_pos k hk
  change _ * copies ≤ _
  apply (Nat.le_div_iff_mul_le hPos).mp
  refine FloodAsymmetryClassCount.card_selected_classes_mul_le_of_completion_cap V
    (fun c => selected (classSeidelRank c)) (fun G => selected (seidel G).rank)
    (fun e h => seidel_rank_eq_of_iso e ▸ h) (fun _ h => h) _ ?_
  intro H a hH
  apply (Nat.le_div_iff_mul_le hPos).mpr
  let Γ := {G : Completion H a // selected (seidel G.val).rank}
  letI : Fintype Γ := Fintype.ofFinite _
  change Nat.card Γ * copies ≤ _
  rw [Nat.card_eq_fintype_card]
  refine card_completion_family_mul_le_of_column_records H a hH
    (⟨Subtype.val, Subtype.val_injective⟩ : Γ ↪ Completion H a) k cap copies hCap ?_
  intro G
  exact rootedSchur_card_spanningPositions_ge H a hH k (by omega) G.val (hRank _ G.property)

theorem card_classes_mul_le_of_seidel_and_column_bound (V : Type*) [Fintype V] [DecidableEq V]
    (k cap : ℕ) (hk : k ≤ 84) (hCap : 1447982 ≤ cap)
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 14 + k) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880 ≤
      10395 ^ 14 * ((84 : ℕ).choose k * cap ^ k) :=
  card_classes_mul_le_of_seidel_with_column_cap V k cap hk
    ((show 1317716 ≤ 1447982 by decide).trans hCap) hRank

/-- Apply the rooted column count to isomorphism classes. -/
theorem card_classes_mul_le_of_seidel_bound (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : k ≤ 84)
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 14 + k) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) * 63866880 ≤
      10395 ^ 14 * ((84 : ℕ).choose k * 2557535 ^ k) :=
  FloodAsymmetryClassCount.card_classes_mul_le_of_completion_cap V _
    (fun H a hH => card_completion_le_of_seidel_bound H a hH k hk
      (fun G => hRank G.val G.property.1))

/-- Unconditional upper bound on the asymmetric isomorphism classes. -/
theorem card_classes_lt_27_mul_pow295 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 27 * 10 ^ 295 := by
  have h := card_classes_mul_le_of_seidel_bound V 35 (by norm_num)
    (fun G hG => FloodAsymmetryExteriorOperator.seidel_rank_le_49 G hG)
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The smaller bound under the uniform Seidel rank limit of 42. -/
theorem card_classes_lt_11_mul_pow249_of_seidel_rank_le_42
    (V : Type*) [Fintype V] [DecidableEq V]
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 42) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 11 * 10 ^ 249 := by
  have h := card_classes_mul_le_of_seidel_bound V 28 (by norm_num) hRank
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

end RootedMatrices

end

end FloodAsymmetrySchurCount
end

section

/-!
# Rational projectors and rank reduction

A nonsingular principal minor of the reduction of a symmetric integral
matrix has nonzero determinant over the integers. This transfers a
rational rank bound to the reduction without enumerating any minors.
-/

namespace FloodAsymmetryRankReduction

open Matrix Module
open FloodGraphFoundation
open FloodAsymmetrySharedTriangles (K gram seidel seidel_rank_eq_gram_rank)
open FloodAsymmetrySchurCount (classSeidelRank)
open scoped BigOperators

noncomputable section

/-- Reduction modulo a prime cannot increase the rank of a symmetric
integer matrix. -/
theorem rank_mod_le_rank_rat {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ) [Fact p.Prime]
    (A : Matrix V V ℤ) (hA : Aᵀ = A) :
    (A.map (Int.castRingHom (ZMod p))).rank ≤ (A.map (Int.castRingHom ℚ)).rank := by
  let f := Int.castRingHom (ZMod p)
  let R := A.map f
  have hR : Rᵀ = R := by
    ext i j
    exact congrArg f (congrFun (congrFun hA i) j)
  obtain ⟨s, hCard, hUnit⟩ := FloodAsymmetrySchurCount.exists_nonsingular_principal R hR
  let i : ↥s → V := Subtype.val
  let B := A.submatrix i i
  have hDetMod : f B.det ≠ 0 := by
    rw [f.map_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hDetInt : B.det ≠ 0 := by
    intro hz
    exact hDetMod (by rw [hz, map_zero])
  let g := Int.castRingHom ℚ
  have hDetRat : IsUnit (B.map g).det := by
    change IsUnit (g.mapMatrix B).det
    rw [← g.map_det, isUnit_iff_ne_zero]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hDetInt
  have hBRank : (B.map g).rank = Fintype.card ↥s :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hDetRat)
  calc
    R.rank = Fintype.card ↥s := by rw [Fintype.card_coe, hCard]
    _ = (B.map g).rank := hBRank.symm
    _ = ((A.map g).submatrix i i).rank := rfl
    _ ≤ (A.map g).rank := Matrix.rank_submatrix_le _ _ _

/-- Scaling a matrix by a nonzero field element preserves rank. -/
theorem rank_smul_of_ne_zero {F U : Type*} [Field F] [Fintype U]
    (c : F) (hc : c ≠ 0) (M : Matrix U U F) : (c • M).rank = M.rank := by
  have hMap : (c • M).mulVecLin = c • M.mulVecLin := by
    apply LinearMap.ext
    intro x
    simp
  rw [Matrix.rank, Matrix.rank, hMap, LinearMap.range_smul _ _ hc]

/-- The ranks of an idempotent and its complement add to the ambient dimension. -/
theorem rank_add_rank_complement {F U : Type*} [Field F] [Fintype U] [DecidableEq U]
    (A : Matrix U U F) (hA : A * A = A) : A.rank + (1 - A).rank = Fintype.card U := by
  let a := A.mulVecLin
  have ha (x : U → F) : a (a x) = a x := by
    change A *ᵥ (A *ᵥ x) = A *ᵥ x
    rw [Matrix.mulVec_mulVec, hA]
  have hLin : (1 - A).mulVecLin = LinearMap.id - a := by
    apply LinearMap.ext
    intro x
    change (1 - A) *ᵥ x = x - A *ᵥ x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hRange : LinearMap.range (LinearMap.id - a) = LinearMap.ker a := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change a (y - a y) = 0
      rw [map_sub, ha, sub_self]
    · intro h
      exact ⟨x, by change x - a x = x; rw [LinearMap.mem_ker.mp h, sub_zero]⟩
  rw [Matrix.rank, Matrix.rank, hLin, hRange]
  exact (LinearMap.finrank_range_add_finrank_ker a).trans (Module.finrank_pi F)

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance adjacencyDecidable (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable (G : SimpleGraph V)

private def ones (R : Type*) [One R] : Matrix V V R := of (fun _ _ => 1)

/-- The integral numerator of the eigenvalue-minus-four projector. -/
def scaledGram (R : Type*) [CommRing R] : Matrix V V R :=
  (27 : R) • 1 - (9 : R) • G.adjMatrix R + ones R

omit [Fintype V] in
theorem scaledGram_transpose (R : Type*) [CommRing R] : (scaledGram G R)ᵀ = scaledGram G R := by
  simp [scaledGram, transpose_add, transpose_sub, transpose_smul, G.transpose_adjMatrix]
  rfl

omit [Fintype V] in
theorem scaledGram_map_int (R : Type*) [CommRing R] :
    (scaledGram G ℤ).map (Int.castRingHom R) = scaledGram G R := by
  ext i j
  change Int.castRingHom R (scaledGram G ℤ i j) = scaledGram G R i j
  simp only [scaledGram, ones, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul, of_apply]
  by_cases he : i = j <;> by_cases ha : G.Adj i j <;> norm_num [he, ha]

theorem scaledGram_sq (R : Type*) [CommRing R] (hG : G.IsSRGWith 99 14 1 2) :
    scaledGram G R * scaledGram G R = (63 : R) • scaledGram G R := by
  let A := G.adjMatrix R
  let J : Matrix V V R := ones R
  have hQuad : A * A + A = (12 : R) • 1 + (2 : R) • J := adjacency_equation G R hG
  have hSq : A * A = (12 : R) • 1 + (2 : R) • J - A := (eq_sub_iff_add_eq).mpr hQuad
  have hAJ : A * J = (14 : R) • J := by
    ext i j
    have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := R) (a := 1)
      hG.regular (v := i)
    simpa [A, J, ones, Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct] using h
  have hJA : J * A = (14 : R) • J := by
    have h := congrArg Matrix.transpose hAJ
    have hJ : Jᵀ = J := rfl
    rw [Matrix.transpose_mul, hJ, Matrix.transpose_smul, hJ, G.transpose_adjMatrix] at h
    exact h
  have hJJ : J * J = (99 : R) • J := by
    ext i j
    simp [J, ones, Matrix.mul_apply, Matrix.smul_apply, hG.card]
  change ((27 : R) • 1 - (9 : R) • A + J) * ((27 : R) • 1 - (9 : R) • A + J) =
    (63 : R) • ((27 : R) • 1 - (9 : R) • A + J)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  rw [hSq, hAJ, hJA, hJJ]
  module

private def rationalProjector : Matrix V V ℚ := (63 : ℚ)⁻¹ • scaledGram G ℚ

private theorem rationalProjector_idempotent (hG : G.IsSRGWith 99 14 1 2) :
    IsIdempotentElem (rationalProjector G) := by
  change rationalProjector G * rationalProjector G = rationalProjector G
  rw [rationalProjector, Matrix.smul_mul, Matrix.mul_smul, scaledGram_sq G ℚ hG]
  norm_num [smul_smul]

/-- The rational numerator has rank 44 by the trace of its projector. -/
theorem scaledGram_rank_rat (hG : G.IsSRGWith 99 14 1 2) : (scaledGram G ℚ).rank = 44 := by
  have hTrace : (scaledGram G ℚ).trace = 2772 := by
    simp [scaledGram, ones, Matrix.trace, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, hG.card]
    norm_num
  have hPTrace : (rationalProjector G).trace = 44 := by
    rw [rationalProjector, Matrix.trace_smul, hTrace, smul_eq_mul]
    norm_num
  have h := FloodQuotientProjectors.trace_eq_rank_of_idempotent _ (rationalProjector_idempotent G hG)
  rw [hPTrace] at h
  have hr : (rationalProjector G).rank = 44 := by exact_mod_cast h.symm
  rw [rationalProjector, rank_smul_of_ne_zero _ (by norm_num)] at hr
  exact hr

omit [Fintype V] in
private theorem scaledGram_eq_smul_gram : scaledGram G K = (2 : K) • gram G := by
  ext i j
  simp only [scaledGram, FloodAsymmetrySharedTriangles.gram, ones, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, of_apply]
  rw [show (27 : K) = 2 * 3 by decide, show (9 : K) = 2 by decide, show (1 : K) = 2 * 4 by decide]
  ring

/-- The rational projector gives an unconditional rank bound over F₇. -/
theorem seidel_rank_le_44 (hG : G.IsSRGWith 99 14 1 2) : (seidel G).rank ≤ 44 := by
  have h := rank_mod_le_rank_rat 7 (scaledGram G ℤ) (scaledGram_transpose G ℤ)
  rw [scaledGram_map_int G K, scaledGram_map_int G ℚ,
    scaledGram_eq_smul_gram, rank_smul_of_ne_zero _ (by decide), scaledGram_rank_rat G hG] at h
  simpa only [seidel_rank_eq_gram_rank] using h

section Binary

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Over the binary field the adjacency of a Conway graph is a projection. -/
theorem adjMatrix_mul_self_mod_two (hG : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix (ZMod 2) * G.adjMatrix (ZMod 2) = G.adjMatrix (ZMod 2) := by
  let A := G.adjMatrix (ZMod 2)
  have h : A * A + A = (12 : ZMod 2) • 1 + (2 : ZMod 2) • ones (ZMod 2) := adjacency_equation G (ZMod 2) hG
  rw [show (12 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide, zero_smul, zero_smul, add_zero] at h
  change A * A = A
  calc
    _ = -A := eq_neg_of_add_eq_zero_left h
    _ = _ := by rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]

private def threeNumerator (R : Type*) [CommRing R] : Matrix V V R :=
  (44 : R) • 1 + (11 : R) • G.adjMatrix R - (2 : R) • ones R

private def threeNumeratorComplement (R : Type*) [CommRing R] : Matrix V V R :=
  (77 : R) • 1 - threeNumerator G R

omit [Fintype V] in
private theorem threeNumerator_transpose (R : Type*) [CommRing R] :
    (threeNumerator G R)ᵀ = threeNumerator G R := by
  simp only [threeNumerator, transpose_sub, transpose_add, transpose_smul, transpose_one, G.transpose_adjMatrix]
  rfl

omit [Fintype V] in
private theorem threeNumeratorComplement_transpose (R : Type*) [CommRing R] :
    (threeNumeratorComplement G R)ᵀ = threeNumeratorComplement G R := by
  rw [threeNumeratorComplement, transpose_sub, transpose_smul, transpose_one, threeNumerator_transpose]

omit [Fintype V] in
private theorem threeNumerator_map_int (R : Type*) [CommRing R] :
    (threeNumerator G ℤ).map (Int.castRingHom R) = threeNumerator G R := by
  ext a b
  change Int.castRingHom R (threeNumerator G ℤ a b) = threeNumerator G R a b
  simp only [threeNumerator, ones, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul, of_apply]
  by_cases h : a = b <;> by_cases ha : G.Adj a b <;> norm_num [h, ha]

private theorem threeNumeratorComplement_map_int (R : Type*) [CommRing R] :
    (threeNumeratorComplement G ℤ).map (Int.castRingHom R) = threeNumeratorComplement G R := by
  let f := Int.castRingHom R
  have h77 : f.mapMatrix ((77 : ℤ) • (1 : Matrix V V ℤ)) = (77 : R) • 1 := by
    ext a b
    change f (((77 : ℤ) • (1 : Matrix V V ℤ)) a b) = ((77 : R) • (1 : Matrix V V R)) a b
    by_cases h : a = b <;> norm_num [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, h, f]
  have h := threeNumerator_map_int G R
  change f.mapMatrix (threeNumerator G ℤ) = threeNumerator G R at h
  change f.mapMatrix ((77 : ℤ) • 1 - threeNumerator G ℤ) = _
  rw [map_sub, h77, h]
  rfl

private theorem threeNumerator_ranks_rat (hG : G.IsSRGWith 99 14 1 2) :
    (threeNumerator G ℚ).rank = 54 ∧ (threeNumeratorComplement G ℚ).rank = 45 := by
  let A := G.adjMatrix ℚ
  let J : Matrix V V ℚ := ones ℚ
  let P := rationalProjector G
  let C := (99 : ℚ)⁻¹ • J
  have hAJ : A * J = (14 : ℚ) • J := by
    ext a b
    have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℚ) (a := 1)
      hG.regular (v := a)
    simpa [A, J, ones, Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct] using h
  have hJJ : J * J = (99 : ℚ) • J := by
    ext a b
    simp [J, ones, Matrix.mul_apply, Matrix.smul_apply, hG.card]
  have hPJ : P * J = 0 := by
    change ((63 : ℚ)⁻¹ • ((27 : ℚ) • 1 - (9 : ℚ) • A + J)) * J = 0
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, hAJ, hJJ]
    module
  have hPC : P * C = 0 := by rw [show C = (99 : ℚ)⁻¹ • J from rfl, Matrix.mul_smul, hPJ, smul_zero]
  have hPT : Pᵀ = P := by simp only [P, rationalProjector, transpose_smul, scaledGram_transpose]
  have hCT : Cᵀ = C := rfl
  have hCP : C * P = 0 := by
    have h := congrArg Matrix.transpose hPC
    simpa only [transpose_mul, hCT, hPT, transpose_zero] using h
  have hP : P * P = P := (rationalProjector_idempotent G hG).eq
  have hC : C * C = C := by
    change ((99 : ℚ)⁻¹ • J) * ((99 : ℚ)⁻¹ • J) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, hJJ]
    change _ = (99 : ℚ)⁻¹ • J
    module
  have hSum : (P + C) * (P + C) = P + C := by
    simp only [Matrix.add_mul, Matrix.mul_add, hP, hC, hPC, hCP, add_zero, zero_add]
  have hPTrace : P.trace = 44 := by
    rw [FloodQuotientProjectors.trace_eq_rank_of_idempotent P (rationalProjector_idempotent G hG)]
    change ((rationalProjector G).rank : ℚ) = 44
    rw [rationalProjector, rank_smul_of_ne_zero _ (by norm_num), scaledGram_rank_rat G hG]
    norm_num
  have hCTrace : C.trace = 1 := by
    simp [C, J, ones, Matrix.trace, hG.card]
  have hTrace : (P + C).trace = 45 := by rw [Matrix.trace_add, hPTrace, hCTrace]; norm_num
  have hRank : (P + C).rank = 45 := by
    have h := FloodQuotientProjectors.trace_eq_rank_of_idempotent (P + C) hSum
    rw [hTrace] at h
    exact_mod_cast h.symm
  have hRankCompl := rank_add_rank_complement (P + C) hSum
  rw [hRank, hG.card] at hRankCompl
  have hNumerator : threeNumerator G ℚ = (77 : ℚ) • (1 - (P + C)) := by
    change (44 : ℚ) • 1 + (11 : ℚ) • A - (2 : ℚ) • J =
      (77 : ℚ) • (1 - ((63 : ℚ)⁻¹ • ((27 : ℚ) • 1 - (9 : ℚ) • A + J) + (99 : ℚ)⁻¹ • J))
    module
  have hComplement : threeNumeratorComplement G ℚ = (77 : ℚ) • (P + C) := by
    rw [threeNumeratorComplement, hNumerator, smul_sub, sub_sub_cancel]
  constructor
  · rw [hNumerator, rank_smul_of_ne_zero _ (by norm_num)]
    omega
  · rw [hComplement, rank_smul_of_ne_zero _ (by norm_num), hRank]

/-- The binary adjacency projection has rank 54. The two complementary
rational numerators give both inequalities after reduction. -/
theorem adjMatrix_rank_mod_two (hG : G.IsSRGWith 99 14 1 2) :
    (G.adjMatrix (ZMod 2)).rank = 54 := by
  let A := G.adjMatrix (ZMod 2)
  have hRed : threeNumerator G (ZMod 2) = A := by
    rw [threeNumerator, show (44 : ZMod 2) = 0 by decide, show (11 : ZMod 2) = 1 by decide,
      show (2 : ZMod 2) = 0 by decide, zero_smul, zero_smul, one_smul, zero_add, sub_zero]
  have hRedCompl : threeNumeratorComplement G (ZMod 2) = 1 - A := by
    rw [threeNumeratorComplement, show (77 : ZMod 2) = 1 by decide, one_smul, hRed]
  have hR := threeNumerator_ranks_rat G hG
  have hMain := rank_mod_le_rank_rat 2 (threeNumerator G ℤ) (threeNumerator_transpose G ℤ)
  rw [threeNumerator_map_int G (ZMod 2), threeNumerator_map_int G ℚ, hRed, hR.1] at hMain
  have hCompl := rank_mod_le_rank_rat 2 (threeNumeratorComplement G ℤ) (threeNumeratorComplement_transpose G ℤ)
  rw [threeNumeratorComplement_map_int G (ZMod 2), threeNumeratorComplement_map_int G ℚ, hRedCompl, hR.2] at hCompl
  have hTotal := rank_add_rank_complement A (adjMatrix_mul_self_mod_two G hG)
  rw [hG.card] at hTotal
  change A.rank = 54
  omega

end Binary

/-- The rational rank bound reduces the unconditional count to thirty
spanning columns of the exterior Schur complement. -/
theorem card_classes_lt_26_mul_pow262 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 26 * 10 ^ 262 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_bound V 30
    (by norm_num) (fun G hG => seidel_rank_le_44 G hG)
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The grouped column capacity gives a sharper unconditional count. -/
theorem card_classes_lt_97_mul_pow254 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 97 * 10 ^ 254 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_and_column_bound V
    30 1447982 (by norm_num) le_rfl (fun G hG => seidel_rank_le_44 G hG)
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The grouped count with a uniform bound of 42 on the Seidel rank. -/
theorem card_classes_lt_14_mul_pow242_of_seidel_rank_le_42
    (V : Type*) [Fintype V] [DecidableEq V]
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 42) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 14 * 10 ^ 242 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_and_column_bound V
    28 1447982 (by norm_num) le_rfl hRank
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The two groups with at most one copy give the sharper unconditional count. -/
theorem card_classes_lt_58_mul_pow253 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 58 * 10 ^ 253 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_column_cap V
    30 1317716 (by norm_num) le_rfl (fun G hG => seidel_rank_le_44 G hG)
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The sharper count under the uniform Seidel rank bound of 42. -/
theorem card_classes_lt_94_mul_pow240_of_seidel_rank_le_42
    (V : Type*) [Fintype V] [DecidableEq V]
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 42) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 94 * 10 ^ 240 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_column_cap V
    28 1317716 (by norm_num) le_rfl hRank
  refine Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- Every graph admits at least 1,431 spanning choices of thirty columns. -/
theorem card_classes_lt_41_mul_pow250 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 41 * 10 ^ 250 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_independent_pairs V
    30 1317716 (by norm_num) le_rfl (fun G hG => seidel_rank_le_44 G hG)
  refine Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_))
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The count with spanning multiplicity under the uniform rank bound of 42. -/
theorem card_classes_lt_61_mul_pow237_of_seidel_rank_le_42
    (V : Type*) [Fintype V] [DecidableEq V]
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 42) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 61 * 10 ^ 237 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_independent_pairs V
    28 1317716 (by norm_num) le_rfl hRank
  refine Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_))
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- Independent exterior choices through size four improve the unconditional count. -/
theorem card_classes_lt_111_mul_pow248 (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 111 * 10 ^ 248 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_small_independent_sets V
    30 1317716 (by norm_num) le_rfl (fun G hG => seidel_rank_le_44 G hG)
  refine Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_))
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

/-- The improved count under the uniform Seidel rank limit of 42. -/
theorem card_classes_lt_132_mul_pow235_of_seidel_rank_le_42
    (V : Type*) [Fintype V] [DecidableEq V]
    (hRank : ∀ G : SimpleGraph V, G.IsSRGWith 99 14 1 2 → (seidel G).rank ≤ 42) :
    Fintype.card (FloodAsymmetryClassCount.Classes V) < 132 * 10 ^ 235 := by
  have h := FloodAsymmetrySchurCount.card_classes_mul_le_of_seidel_with_small_independent_sets V
    28 1317716 (by norm_num) le_rfl hRank
  refine Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (h.trans_lt ?_))
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem class_seidel_rank_le_44 (c : FloodAsymmetryClassCount.Classes V) : classSeidelRank c ≤ 44 := by
  refine Quotient.inductionOn c (fun G => ?_)
  exact seidel_rank_le_44 G.val G.property.1

theorem card_exact_rank_eq_zero_above_44 (V : Type*) [Fintype V] [DecidableEq V]
    (r : ℕ) (hr : 44 < r) :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c = r} = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun c => ?_⟩
  have h := class_seidel_rank_le_44 c.val
  rw [c.property] at h
  exact (not_le_of_gt hr) h

private theorem card_selected_ranks_lt_of_numerical_bound (V : Type*) [Fintype V] [DecidableEq V]
    (selected : ℕ → Prop) (k limit : ℕ) (hk : k ≤ 82) (hRank : ∀ r, selected r → r ≤ 14 + k)
    (hNum : 10395 ^ 14 * ((84 : ℕ).choose k * 1317716 ^ k) <
      (limit * 63866880) * FloodAsymmetryColumnSpan.independentSetLowerBound 7 (84 - k)) :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // selected (classSeidelRank c)} < limit := by
  have h := FloodAsymmetrySchurCount.card_selected_ranks_mul_le V selected k 1317716 hk le_rfl hRank
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (h.trans_lt hNum))

theorem card_classes_of_rank_le_36_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ 36} < 732 * 10 ^ 195 := by
  refine card_selected_ranks_lt_of_numerical_bound V (fun r => r ≤ 36) 22 _ (by norm_num) (fun _ h => h) ?_
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem card_classes_of_rank_le_38_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ 38} < 11 * 10 ^ 210 := by
  refine card_selected_ranks_lt_of_numerical_bound V (fun r => r ≤ 38) 24 _ (by norm_num) (fun _ h => h) ?_
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem card_classes_of_rank_le_40_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ 40} < 133 * 10 ^ 222 := by
  refine card_selected_ranks_lt_of_numerical_bound V (fun r => r ≤ 40) 26 _ (by norm_num) (fun _ h => h) ?_
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem card_classes_of_rank_le_42_lt (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card {c : FloodAsymmetryClassCount.Classes V // classSeidelRank c ≤ 42} < 132 * 10 ^ 235 := by
  refine card_selected_ranks_lt_of_numerical_bound V (fun r => r ≤ 42) 28 _ (by norm_num) (fun _ h => h) ?_
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

end Graph

end

end FloodAsymmetryRankReduction
end
