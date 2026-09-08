/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import Mathlib

/-!
Finite-set moment and capacity arguments of the K33 r=3 flag notes.
The hypotheses record degree sums, the second moment, and actual local
capacity sets. Their derivation from the SRG and affine flag model remains
a separate graph-to-counting bridge.
-/

namespace FloodNewFlags

open Finset

def mass {ι : Type*} (A B : Finset ι) (E : ι → ι → ℤ) : ℤ :=
  ∑ u ∈ A, ∑ v ∈ B, E u v

theorem mass_symm {ι : Type*} (A B : Finset ι) (E : ι → ι → ℤ)
    (hsym : ∀ u v, E u v = E v u) : mass A B E = mass B A E := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  exact hsym u v

/-- The complete edge ledger from row balance, by actual finite incidence sums. -/
theorem incidence_ledger {ι : Type*}
    (U V X : Finset ι) (E : ι → ι → ℤ) (a : ℤ)
    (hU : U.card = 27) (hV : V.card = 27) (hX : X.card = 27)
    (hsym : ∀ u v, E u v = E v u)
    (hbal : ∀ w, (∑ u ∈ U, E w u) = ∑ v ∈ V, E w v)
    (hrow : ∀ w, (∑ u ∈ U, E w u) + (∑ v ∈ V, E w v) +
      (∑ x ∈ X, E w x) = 12)
    (ha : mass U U E = 2 * a) :
    mass V V E = 2 * a ∧ mass U V E = 2 * a ∧
    mass U X E = 324 - 4 * a ∧ mass V X E = 324 - 4 * a ∧
    mass X X E = 8 * a - 324 := by
  have hb (S : Finset ι) : mass S U E = mass S V E :=
    sum_congr rfl (fun w _ => hbal w)
  have hx (S : Finset ι) :
      mass S X E = 12 * S.card - 2 * mass S U E := by
    have hp : ∀ w, (∑ x ∈ X, E w x) = 12 - 2 * (∑ u ∈ U, E w u) := by
      intro w
      have h1 := hbal w
      have h2 := hrow w
      linarith
    unfold mass
    calc
      (∑ w ∈ S, ∑ x ∈ X, E w x) =
          ∑ w ∈ S, (12 - 2 * (∑ u ∈ U, E w u)) :=
        sum_congr rfl (fun w _ => hp w)
      _ = _ := by
        simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
  have huv : mass U V E = 2 * a := (hb U).symm.trans ha
  have hvu : mass V U E = 2 * a := (mass_symm V U E hsym).trans huv
  have hvv : mass V V E = 2 * a := (hb V).symm.trans hvu
  have hux : mass U X E = 324 - 4 * a := by
    rw [hx U, hU, ha]
    ring
  have hvx : mass V X E = 324 - 4 * a := by
    rw [hx V, hV, hvu]
    ring
  have hxu : mass X U E = 324 - 4 * a := (mass_symm X U E hsym).trans hux
  have hxx : mass X X E = 8 * a - 324 := by
    rw [hx X, hX, hxu]
    ring
  exact ⟨hvv, huv, hux, hvx, hxx⟩

theorem square_column_sum {ρ κ : Type*}
    (R : Finset ρ) (C : Finset κ) (E : ρ → κ → ℤ) :
    (∑ w ∈ R, (∑ u ∈ C, E w u) ^ 2) =
      ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ R, E w u * E w v := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

/--
Derive the flag second moment from the actual common-neighbor identity and
the six incidences at each of the nine core points.
-/
theorem second_moment_from_incidence {ι π : Type*}
    [DecidableEq ι] [DecidableEq π]
    (B U : Finset ι) (P : Finset π) (E : ι → ι → ℤ) (M : π → ι → ℤ)
    (a : ℤ) (hU : U.card = 27) (hP : P.card = 9)
    (hpoint : ∀ p ∈ P, ∑ u ∈ U, M p u = 6)
    (ha : mass U U E = 2 * a)
    (hcommon : ∀ u ∈ U, ∀ v ∈ U,
      (∑ w ∈ B, E w u * E w v) =
        (if u = v then 12 else 0) + 2 - E u v -
          (∑ p ∈ P, M p u * M p v)) :
    (∑ w ∈ B, (∑ u ∈ U, E w u) ^ 2) = 1458 - 2 * a := by
  have hcore : (∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ P, M p u * M p v) = 324 := by
    rw [← square_column_sum]
    calc
      (∑ p ∈ P, (∑ u ∈ U, M p u) ^ 2) = ∑ _p ∈ P, (36 : ℤ) := by
        apply sum_congr rfl
        intro p hp
        rw [hpoint p hp]
        norm_num
      _ = 324 := by simp [hP]
  have hdiag : (∑ u ∈ U, ∑ v ∈ U, if u = v then (12 : ℤ) else 0) = 324 := by
    calc
      (∑ u ∈ U, ∑ v ∈ U, if u = v then (12 : ℤ) else 0) =
          ∑ _u ∈ U, (12 : ℤ) := by
        apply sum_congr rfl
        intro u hu
        simp [hu]
      _ = 324 := by simp [hU]
  rw [square_column_sum]
  have heq : (∑ u ∈ U, ∑ v ∈ U, ∑ w ∈ B, E w u * E w v) =
      ∑ u ∈ U, ∑ v ∈ U,
        ((if u = v then (12 : ℤ) else 0) + 2 - E u v -
          (∑ p ∈ P, M p u * M p v)) := by
    apply sum_congr rfl
    intro u hu
    exact sum_congr rfl (fun v hv => hcommon u hu v hv)
  rw [heq]
  simp only [sum_sub_distrib, sum_add_distrib]
  change (∑ u ∈ U, ∑ v ∈ U, if u = v then (12 : ℤ) else 0) +
      (∑ _u ∈ U, ∑ _v ∈ U, (2 : ℤ)) - mass U U E -
      (∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ P, M p u * M p v) = _
  rw [hdiag, ha, hcore]
  simp [hU]
  ring

theorem consecutive_lower (n r : ℤ) :
    (2 * r + 1) * n - r * (r + 1) ≤ n ^ 2 := by
  by_cases h : n ≤ r
  · have hmul : 0 ≤ (r - n) * (r + 1 - n) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · have hmul : 0 ≤ (n - r) * (n - r - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem sum_square_lower {ι : Type*} (s : Finset ι) (d : ι → ℤ) (r : ℤ) :
    (2 * r + 1) * (∑ i ∈ s, d i) - r * (r + 1) * s.card ≤
      ∑ i ∈ s, d i ^ 2 := by
  have h := sum_le_sum (s := s) (fun i _ => consecutive_lower (d i) r)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  nlinarith only [h]

/-- Sections 4--6 of the flag note: the actual edge count lies in [48,57]. -/
theorem edge_window {ι : Type*}
    (U V X : Finset ι) (d : ι → ℤ) (a : ℤ)
    (hU : U.card = 27) (hV : V.card = 27) (hX : X.card = 27)
    (hsU : ∑ i ∈ U, d i = 2 * a)
    (hsV : ∑ i ∈ V, d i = 2 * a)
    (hsX : ∑ i ∈ X, d i = 324 - 4 * a)
    (hsecond : (∑ i ∈ U, d i ^ 2) + (∑ i ∈ V, d i ^ 2) +
        (∑ i ∈ X, d i ^ 2) = 1458 - 2 * a)
    (hdiv : 3 ∣ a) : 48 ≤ a ∧ a ≤ 57 := by
  have hu3 := sum_square_lower U d 3
  have hv3 := sum_square_lower V d 3
  have hx5 := sum_square_lower X d 5
  have hu4 := sum_square_lower U d 4
  have hv4 := sum_square_lower V d 4
  have hx3 := sum_square_lower X d 3
  rw [hU, hsU] at hu3 hu4
  rw [hV, hsV] at hv3 hv4
  rw [hX, hsX] at hx5 hx3
  norm_num at hu3 hv3 hx5 hu4 hv4 hx3
  have hlo : 324 ≤ 7 * a := by linarith
  have hhi : 5 * a ≤ 297 := by linarith
  obtain ⟨k, hk⟩ := hdiv
  omega

/-- The edge window with the ledger and second moment both derived from incidence data. -/
theorem incidence_edge_window {ι π : Type*}
    [DecidableEq ι] [DecidableEq π]
    (B U V X : Finset ι) (P : Finset π)
    (E : ι → ι → ℤ) (M : π → ι → ℤ) (a : ℤ)
    (hpart : B = U ∪ V ∪ X)
    (hUV : Disjoint U V) (hUX : Disjoint U X) (hVX : Disjoint V X)
    (hU : U.card = 27) (hV : V.card = 27) (hX : X.card = 27)
    (hP : P.card = 9)
    (hsym : ∀ u v, E u v = E v u)
    (hbal : ∀ w, (∑ u ∈ U, E w u) = ∑ v ∈ V, E w v)
    (hrow : ∀ w, (∑ u ∈ U, E w u) + (∑ v ∈ V, E w v) +
      (∑ x ∈ X, E w x) = 12)
    (hpoint : ∀ p ∈ P, ∑ u ∈ U, M p u = 6)
    (ha : mass U U E = 2 * a)
    (hcommon : ∀ u ∈ U, ∀ v ∈ U,
      (∑ w ∈ B, E w u * E w v) =
        (if u = v then 12 else 0) + 2 - E u v -
          (∑ p ∈ P, M p u * M p v))
    (hdiv : 3 ∣ a) : 48 ≤ a ∧ a ≤ 57 := by
  obtain ⟨_, huv, hux, _, _⟩ :=
    incidence_ledger U V X E a hU hV hX hsym hbal hrow ha
  have hsV : (∑ v ∈ V, ∑ u ∈ U, E v u) = 2 * a :=
    (mass_symm V U E hsym).trans huv
  have hsX : (∑ x ∈ X, ∑ u ∈ U, E x u) = 324 - 4 * a :=
    (mass_symm X U E hsym).trans hux
  have hm := second_moment_from_incidence B U P E M a hU hP hpoint ha hcommon
  rw [hpart, sum_union (disjoint_union_left.mpr ⟨hUX, hVX⟩),
    sum_union hUV] at hm
  exact edge_window U V X (fun w => ∑ u ∈ U, E w u) a
    hU hV hX ha hsV hsX hm hdiv

/-- The neighborhood-forest degree bound by finite incidence double counting. -/
theorem coupled_degree_from_capacity {ι π : Type*}
    [DecidableEq ι] [DecidableEq π]
    (neighbors internal : Finset ι) (points : Finset π) (M : π → ι → ℤ)
    (hsubset : internal ⊆ neighbors) (hpoints : points.card = 6)
    (hrow : ∀ v ∈ neighbors,
      (∑ p ∈ points, M p v) = 1 + (if v ∈ internal then 1 else 0))
    (hcap : ∀ p ∈ points, (∑ v ∈ neighbors, M p v) ≤ 1) :
    neighbors.card + internal.card ≤ 6 := by
  have hf : neighbors.filter (fun v => v ∈ internal) = internal := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsubset h, h⟩⟩
  have hcount : (∑ v ∈ neighbors, if v ∈ internal then (1 : ℤ) else 0) =
      internal.card := by
    rw [← sum_filter, hf]
    simp
  have hl : (∑ p ∈ points, ∑ v ∈ neighbors, M p v) ≤ 6 := by
    have h := sum_le_sum (s := points) hcap
    simpa [hpoints] using h
  have heq : (∑ p ∈ points, ∑ v ∈ neighbors, M p v) =
      (neighbors.card : ℤ) + internal.card := by
    rw [sum_comm]
    calc
      (∑ v ∈ neighbors, ∑ p ∈ points, M p v) =
          ∑ v ∈ neighbors, (1 + if v ∈ internal then (1 : ℤ) else 0) :=
        sum_congr rfl hrow
      _ = _ := by rw [sum_add_distrib, hcount]; simp
  rw [heq] at hl
  exact_mod_cast hl

/-- A neighbor set using two permitted points, each of capacity one, has size at most two. -/
theorem two_point_capacity {ι π : Type*} [DecidableEq ι] [DecidableEq π]
    (neighbors : Finset ι) (allowed : Finset π) (point : ι → π)
    (hcard : allowed.card = 2)
    (hmap : ∀ v ∈ neighbors, point v ∈ allowed)
    (hcap : ∀ p ∈ allowed, (neighbors.filter (fun v => point v = p)).card ≤ 1) :
    neighbors.card ≤ 2 := by
  have hinj : (neighbors : Set ι).InjOn point := by
    intro v hv w hw heq
    have hc := card_le_one.mp (hcap (point v) (hmap v hv))
    exact hc v (mem_filter.mpr ⟨hv, rfl⟩) w (mem_filter.mpr ⟨hw, heq.symm⟩)
  have h := card_le_card_of_injOn point (fun v hv => hmap v hv) hinj
  simpa only [hcard] using h

/-- The coupled degree inequality saturates a group containing its two internal free neighbors. -/
theorem saturated_group_degree (d j f : ℤ)
    (hcouple : d + j ≤ 6) (hj : 2 ≤ j) (hf : 2 ≤ f)
    (hdegree : d = 2 + f) : d = 4 ∧ j = 2 ∧ f = 2 := by
  omega

/-- Finite-set version of the strengthened local argument: one saturated group forces a≤54. -/
theorem local_triangle_bound {ι π : Type*} [DecidableEq ι] [DecidableEq π]
    (U G : Finset ι) (free : ι → Finset ι)
    (allowed : ι → Finset π) (point : ι → ι → π)
    (d internal : ι → ℤ) (a : ℤ)
    (hU : U.card = 27)
    (hdegree : ∀ u ∈ U, d u = 2 + (free u).card)
    (hinside : ∀ u ∈ U, u ∈ G →
      d u + internal u ≤ 6 ∧ 2 ≤ internal u ∧ 2 ≤ (free u).card)
    (houtcard : ∀ u ∈ U, u ∉ G → (allowed u).card = 2)
    (houtmap : ∀ u ∈ U, u ∉ G →
      ∀ v ∈ free u, point u v ∈ allowed u)
    (houtcap : ∀ u ∈ U, u ∉ G →
      ∀ p ∈ allowed u, ((free u).filter (fun v => point u v = p)).card ≤ 1)
    (hsum : ∑ u ∈ U, d u = 2 * a) : a ≤ 54 := by
  have hmax : ∀ u ∈ U, d u ≤ 4 := by
    intro u hu
    by_cases hg : u ∈ G
    · obtain ⟨hc, hj, hf⟩ := hinside u hu hg
      have hf' : (2 : ℤ) ≤ ((free u).card : ℤ) := by exact_mod_cast hf
      have h := saturated_group_degree (d u) (internal u) ((free u).card)
        hc hj hf' (hdegree u hu)
      omega
    · have h := two_point_capacity (free u) (allowed u) (point u)
        (houtcard u hu hg) (houtmap u hu hg) (houtcap u hu hg)
      have h' : ((free u).card : ℤ) ≤ 2 := by exact_mod_cast h
      have hd := hdegree u hu
      omega
  have hsumle := sum_le_sum (s := U) hmax
  rw [hsum, sum_const, hU] at hsumle
  norm_num at hsumle
  omega

theorem endpoint_excluded (a : ℤ) (hlocal : a ≤ 54) (hendpoint : a = 57) :
    False := by omega

end FloodNewFlags
