/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
Arithmetic and finite-set certificates from
docs/LOGIC-T6-CELL29-2026-09-08.md.

The terminal contradiction uses actual finite sets and their moments, not a
premise asserting the contradiction. The extraction of these sets and moments
from the 27-by-27 quotient is a separate, currently unformalized bridge.
-/

namespace FloodNewCell29

open Finset

def gapPoly (n : ℤ) : ℤ := n ^ 2 - 3 * n + 2

theorem gapPoly_nonneg (n : ℤ) : 0 ≤ gapPoly n := by
  unfold gapPoly
  by_cases h : n ≤ 1
  · have h1 : 0 ≤ (1 - n) * (2 - n) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · have h1 : 0 ≤ (n - 1) * (n - 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem sum_gapPoly {ι : Type*} (s : Finset ι) (q : ι → ℤ) :
    ∑ i ∈ s, gapPoly (q i) =
      (∑ i ∈ s, q i ^ 2) - 3 * (∑ i ∈ s, q i) + 2 * s.card := by
  simp only [gapPoly, sum_add_distrib, sum_sub_distrib,
    mul_sum, sum_const, nsmul_eq_mul]
  ring

/-- The integer obstruction in equations (14)--(16), for any finite index type. -/
theorem terminal_contradiction {ι : Type*} [DecidableEq ι]
    (Ω U F : Finset ι) (q : ι → ℤ)
    (hΩ : Ω.card = 23) (hU : U.card = 2) (hF : F.card = 5)
    (hUΩ : U ⊆ Ω) (hFΩ : F ⊆ Ω) (hdisj : Disjoint U F)
    (hfirst : ∑ i ∈ Ω, q i = 30)
    (hsecond : ∑ i ∈ Ω, q i ^ 2 = 54)
    (hdiff : (∑ i ∈ U, q i) - (∑ i ∈ F, q i) = 6) : False := by
  have hpoly : ∑ i ∈ Ω, gapPoly (q i) = 10 := by
    rw [sum_gapPoly, hfirst, hsecond, hΩ]
    norm_num
  have hsub : U ∪ F ⊆ Ω := union_subset hUΩ hFΩ
  have hbound :
      (∑ i ∈ U, gapPoly (q i)) + (∑ i ∈ F, gapPoly (q i)) ≤ 10 := by
    rw [← sum_union hdisj, ← hpoly]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => gapPoly_nonneg (q i))
  have hcs :
      (∑ i ∈ U, q i) ^ 2 ≤ 2 * (∑ i ∈ U, q i ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := q)
    simpa only [hU, Nat.cast_ofNat] using h
  have hsqF : 0 ≤ ∑ i ∈ F, q i ^ 2 :=
    sum_nonneg (fun i _ => sq_nonneg (q i))
  have hsqSumF : 0 ≤ (∑ i ∈ F, q i) ^ 2 := sq_nonneg _
  rw [sum_gapPoly, sum_gapPoly, hU, hF] at hbound
  norm_num at hbound
  nlinarith

/-- The row identity (12) forces zero quad flow when the target set has size two. -/
theorem quad_flow_zero
    (d q z p f : ℤ) (hd : d ≤ 4)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hrow : d = 2 + 3 * q + z + p + f) : q = 0 := by
  omega

/-- With a singleton target, the same row identity saturates its weight at two. -/
theorem singleton_weight_two
    (d q z p f : ℤ) (hd : d ≤ 2)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hrow : d = 2 + 3 * q + z + p + f) : d = 2 := by
  omega

/-- Equations (8)--(11) and finite-set cancellation give the decisive equation (12). -/
theorem decisive_row_identity {ι : Type*} [DecidableEq ι]
    (A L R : Finset ι) (d : ι → ℤ)
    (q z p s r v k xc : ℤ)
    (hletters : 2 * q + p + r = 1 + s)
    (hK : k = 5 - v - r)
    (hc : xc + q + v + (r - z) + p = 3)
    (hA : (∑ j ∈ A, d j) = k + s + v)
    (hR : (∑ j ∈ R, d j) = s + xc + v)
    (hgram : (∑ j ∈ L, d j) + (∑ j ∈ R, d j) = 4) :
    (∑ j ∈ A \ L, d j) =
      2 + 3 * q + z + p + (∑ j ∈ L \ A, d j) := by
  have hcancel := sum_sdiff_sub_sum_sdiff (s₁ := L) (s₂ := A) (f := d)
  linarith

/-- Two rows both using a weight-two entry cannot have scalar product at most two. -/
theorem shared_double_contradiction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r t : ι → ℤ) (j : ι) (hj : j ∈ s)
    (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hrj : r j = 2) (htj : t j = 2)
    (hprod : ∑ i ∈ s, r i * t i ≤ 2) : False := by
  have hterm : r j * t j ≤ ∑ i ∈ s, r i * t i :=
    single_le_sum (fun i hi => mul_nonneg (hr i hi) (ht i hi)) hj
  rw [hrj, htj] at hterm
  omega

/-- The beta-one branch from the singleton flow and the quad Gram bound. -/
theorem beta_one_from_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q U : Finset ι) (D : ι → ι → ℤ)
    (hQ : Q.card = 3) (hU : U.card = 1)
    (hnonneg : ∀ w j, 0 ≤ D w j) (hmax : ∀ w j, D w j ≤ 2)
    (hflow : ∀ w ∈ Q, 2 ≤ ∑ j ∈ U, D w j)
    (hgram : ∀ w ∈ Q, ∀ v ∈ Q, w ≠ v →
      (∑ j, D w j * D v j) ≤ 2) : False := by
  obtain ⟨j, hj⟩ := card_eq_one.mp hU
  have hd : ∀ w ∈ Q, D w j = 2 := by
    intro w hw
    have h := hflow w hw
    rw [hj, sum_singleton] at h
    exact le_antisymm (hmax w j) h
  obtain ⟨w, hw, v, hv, hne⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  exact shared_double_contradiction univ (D w) (D v) j (mem_univ j)
    (fun i _ => hnonneg w i) (fun i _ => hnonneg v i)
    (hd w hw) (hd v hv) (hgram w hw v hv hne)

/-- Expanding a squared column sum is exactly a sum of Gram entries. -/
theorem sum_square_column_sum {ρ κ : Type*}
    (R : Finset ρ) (C : Finset κ) (D : ρ → κ → ℤ) :
    (∑ i ∈ R, (∑ j ∈ C, D i j) ^ 2) =
      ∑ j ∈ C, ∑ k ∈ C, ∑ i ∈ R, D i j * D i k := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

/-- The moments 30 and 54 follow from the three quad columns, not from a moment premise. -/
theorem quad_column_moments {ι : Type*} [DecidableEq ι]
    (W Q : Finset ι) (D : ι → ι → ℤ) (hQ : Q.card = 3)
    (hdegree : ∀ w ∈ Q, ∑ j ∈ W, D j w = 10)
    (hgram : ∀ w ∈ Q, ∀ v ∈ Q,
      (∑ j ∈ W, D j w * D j v) = if w = v then 14 else 2) :
    (∑ j ∈ W, ∑ w ∈ Q, D j w) = 30 ∧
      (∑ j ∈ W, (∑ w ∈ Q, D j w) ^ 2) = 54 := by
  constructor
  · rw [sum_comm]
    calc
      (∑ w ∈ Q, ∑ j ∈ W, D j w) = ∑ _w ∈ Q, (10 : ℤ) :=
        sum_congr rfl hdegree
      _ = 30 := by simp [hQ]
  · rw [sum_square_column_sum]
    have hi : ∀ w ∈ Q, (∑ v ∈ Q, ∑ j ∈ W, D j w * D j v) = 18 := by
      intro w hw
      calc
        (∑ v ∈ Q, ∑ j ∈ W, D j w * D j v) =
            ∑ v ∈ Q, ((if w = v then (12 : ℤ) else 0) + 2) := by
          apply sum_congr rfl
          intro v hv
          rw [hgram w hw v hv]
          split_ifs <;> norm_num
        _ = 18 := by simp [sum_add_distrib, hw, hQ]
    calc
      (∑ w ∈ Q, ∑ v ∈ Q, ∑ j ∈ W, D j w * D j v) =
          ∑ _w ∈ Q, (18 : ℤ) := sum_congr rfl hi
      _ = 54 := by simp [hQ]

/--
The full beta-zero integer contradiction from explicit quad-column constraints.
E is the four-element zero support {T}∪Q. The hypotheses are precisely the
entrywise degree, Gram, zero-support and row-flow consequences in Sections 3--5.
-/
theorem beta_zero_from_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q E U F : Finset ι) (D : ι → ι → ℤ)
    (hcard : Fintype.card ι = 27) (hQ : Q.card = 3) (hE : E.card = 4)
    (hU : U.card = 2) (hF : F.card = 5)
    (hUE : Disjoint U E) (hFE : Disjoint F E) (hUF : Disjoint U F)
    (hdegree : ∀ w ∈ Q, ∑ j, D j w = 10)
    (hgram : ∀ w ∈ Q, ∀ v ∈ Q,
      (∑ j, D j w * D j v) = if w = v then 14 else 2)
    (hzero : ∀ j ∈ E, ∀ w ∈ Q, D j w = 0)
    (hflow : ∀ w ∈ Q, (∑ j ∈ U, D j w) - (∑ j ∈ F, D j w) = 2) :
    False := by
  let Ω : Finset ι := univ \ E
  let q : ι → ℤ := fun j => ∑ w ∈ Q, D j w
  have hqzero : ∀ j ∈ E, q j = 0 := by
    intro j hj
    exact sum_eq_zero (fun w hw => hzero j hj w hw)
  have hΩ : Ω.card = 23 := by
    dsimp [Ω]
    simp [card_sdiff, hcard, hE]
  have hUΩ : U ⊆ Ω := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ j, fun he => disjoint_left.mp hUE hj he⟩
  have hFΩ : F ⊆ Ω := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ j, fun he => disjoint_left.mp hFE hj he⟩
  obtain ⟨hm1, hm2⟩ := quad_column_moments univ Q D hQ hdegree hgram
  have hs1 : (∑ j ∈ Ω, q j) = ∑ j, q j := by
    apply sum_subset (subset_univ Ω)
    intro j _ hj
    exact hqzero j (by simpa [Ω] using hj)
  have hs2 : (∑ j ∈ Ω, q j ^ 2) = ∑ j, q j ^ 2 := by
    apply sum_subset (subset_univ Ω)
    intro j _ hj
    rw [hqzero j (by simpa [Ω] using hj)]
    norm_num
  have hfirst : ∑ j ∈ Ω, q j = 30 := hs1.trans hm1
  have hsecond : ∑ j ∈ Ω, q j ^ 2 = 54 := hs2.trans hm2
  have hdiff : (∑ j ∈ U, q j) - (∑ j ∈ F, q j) = 6 := by
    dsimp [q]
    rw [sum_comm, sum_comm (s := F), ← sum_sub_distrib]
    calc
      (∑ w ∈ Q, ((∑ j ∈ U, D j w) - ∑ j ∈ F, D j w)) =
          ∑ _w ∈ Q, (2 : ℤ) := sum_congr rfl hflow
      _ = 6 := by simp [hQ]
  exact terminal_contradiction Ω U F q hΩ hU hF hUΩ hFΩ hUF hfirst hsecond hdiff

/--
Derive the quad degree and Gram constraints from the entrywise quotient master
identity and identical four-point labels. What remains external is the
profile-specific extraction of E,U,F, their sizes, zero support, and row flow.
-/
theorem beta_zero_from_master {ι π : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq π]
    (Q E U F : Finset ι) (D : ι → ι → ℤ) (label : ι → Finset π) (L : Finset π)
    (hcard : Fintype.card ι = 27) (hQ : Q.card = 3) (hE : E.card = 4)
    (hU : U.card = 2) (hF : F.card = 5) (hL : L.card = 4)
    (hUE : Disjoint U E) (hFE : Disjoint F E) (hUF : Disjoint U F)
    (hsym : ∀ w v, D w v = D v w)
    (hlabel : ∀ w ∈ Q, label w = L)
    (hdegree : ∀ w, (∑ j, D w j) = 14 - (label w).card)
    (hmaster : ∀ w v,
      (∑ j, D w j * D j v) + D w v =
        (if w = v then 12 else 0) + 6 - (label w ∩ label v).card)
    (hQQ : ∀ w ∈ Q, ∀ v ∈ Q, D w v = 0)
    (hzero : ∀ j ∈ E, ∀ w ∈ Q, D j w = 0)
    (hflow : ∀ w ∈ Q, (∑ j ∈ U, D w j) - (∑ j ∈ F, D w j) = 2) :
    False := by
  have hcol (w : ι) : (fun j => D j w) = (fun j => D w j) :=
    funext (fun j => hsym j w)
  have hd : ∀ w ∈ Q, ∑ j, D j w = 10 := by
    intro w hw
    change (∑ j, (fun j => D j w) j) = 10
    rw [hcol w, hdegree w, hlabel w hw, hL]
    norm_num
  have hg : ∀ w ∈ Q, ∀ v ∈ Q,
      (∑ j, D j w * D j v) = if w = v then 14 else 2 := by
    intro w hw v hv
    have h := hmaster w v
    rw [hQQ w hw v hv, hlabel w hw, hlabel v hv, inter_self, hL] at h
    have heq : (∑ j, D j w * D j v) = ∑ j, D w j * D j v := by
      apply sum_congr rfl
      intro j _
      rw [hsym j w]
    rw [heq]
    split_ifs at h ⊢ <;> norm_num at h <;> linarith
  have hf : ∀ w ∈ Q, (∑ j ∈ U, D j w) - (∑ j ∈ F, D j w) = 2 := by
    intro w hw
    change (∑ j ∈ U, (fun j => D j w) j) -
      (∑ j ∈ F, (fun j => D j w) j) = 2
    rw [hcol w]
    exact hflow w hw
  exact beta_zero_from_columns Q E U F D hcard hQ hE hU hF hUE hFE hUF
    hd hg hzero hf

end FloodNewCell29
