/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodMoments.lean — the MOMENT LAWS and the A-EDGE LAYER of Round 9
(flood-spectrum.tex, Theorems moments and aedge), kernel-verified.

Over ℝ (hypothesis = the (2,2) block identity, exactly block22's output):
  * path_mass_exact / path_mass_diag — the entrywise identity off and on
    the diagonal ((D²+D)_uu = 18 − Σ_p M_pu²)
  * moment_bilinear — for DISJOINT block sets S, T:
      Σ_{u∈S,v∈T} (D²+D)_uv = 6|S||T| − Σ_p (Σ_{u∈S}M_pu)(Σ_{v∈T}M_pv)
    (the inter-cycle bilinear law; no cycle structure needed)
  * moment_quadratic — for any block set S (diagonal included):
      Σ_{u,v∈S} (D²+D)_uv = 6|S|² + 12|S| − Σ_p (Σ_{u∈S}M_pu)²
    (the intra-cycle quadratic law)
  * a_edge_support — an A-edge with zero two-step walk weight forces its
    endpoints to share exactly 5 points

Over ℤ (hypotheses = quotient identity + D = A + 2B):
  * a_edge_parity — at an A-edge, the common-A-neighbour count satisfies
    (A²)_uv + 1 + (MᵀM)_uv ≡ 0 (mod 2)

No sorry, standard axioms only.
-/

import Mathlib

open Matrix Finset

namespace FloodMoments

/-- All-ones matrix (same shape as FloodBlocks.J). -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- The entrywise identity, off-diagonal. -/
theorem path_mass_exact {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (u v : Fin m) (huv : u ≠ v) :
    (D * D) u v + D u v = 6 - ∑ p, M p u * M p v := by
  have h := congrFun (congrFun hq u) v
  simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
         Matrix.smul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
         smul_eq_mul, Matrix.one_apply_ne huv] using h

/-- The entrywise identity, on the diagonal. -/
theorem path_mass_diag {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (u : Fin m) :
    (D * D) u u + D u u = 18 - ∑ p, M p u * M p u := by
  have h := congrFun (congrFun hq u) u
  have h18 : (6 : ℝ) + 12 = 18 := by norm_num
  simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
         Matrix.smul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
         smul_eq_mul, Matrix.one_apply_eq, h18] using h

/-- THE INTER-CYCLE BILINEAR LAW.  For disjoint block sets S, T, the
total walk-plus-direct weight between them is determined by the pattern
masses. -/
theorem moment_bilinear {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (S T : Finset (Fin m)) (hdisj : Disjoint S T) :
    ∑ u ∈ S, ∑ v ∈ T, ((D * D) u v + D u v)
      = 6 * S.card * T.card
        - ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ T, M p v) := by
  have hne : ∀ u ∈ S, ∀ v ∈ T, u ≠ v := by
    intro u hu v hv he
    exact (Finset.disjoint_left.mp hdisj hu) (he ▸ hv)
  calc ∑ u ∈ S, ∑ v ∈ T, ((D * D) u v + D u v)
      = ∑ u ∈ S, ∑ v ∈ T, ((6 : ℝ) - ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        refine Finset.sum_congr rfl (fun v hv => ?_)
        exact path_mass_exact M D hq u v (hne u hu v hv)
    _ = ∑ u ∈ S, ((T.card : ℝ) * 6 - ∑ v ∈ T, ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ) * ((T.card : ℝ) * 6)
        - ∑ u ∈ S, ∑ v ∈ T, ∑ p, M p u * M p v := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = 6 * S.card * T.card
        - ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ T, M p v) := by
        have hswap : ∑ u ∈ S, ∑ v ∈ T, ∑ p, M p u * M p v
            = ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ T, M p v) := by
          calc ∑ u ∈ S, ∑ v ∈ T, ∑ p, M p u * M p v
              = ∑ u ∈ S, ∑ p, ∑ v ∈ T, M p u * M p v := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
            _ = ∑ p, ∑ u ∈ S, ∑ v ∈ T, M p u * M p v := Finset.sum_comm
            _ = ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ T, M p v) := by
                refine Finset.sum_congr rfl (fun p _ => ?_)
                rw [Finset.sum_mul_sum]
        rw [hswap]
        ring

/-- THE INTRA-CYCLE QUADRATIC LAW (diagonal included). -/
theorem moment_quadratic {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (S : Finset (Fin m)) :
    ∑ u ∈ S, ∑ v ∈ S, ((D * D) u v + D u v)
      = 6 * S.card * S.card + 12 * S.card
        - ∑ p, (∑ u ∈ S, M p u) * (∑ u ∈ S, M p u) := by
  have hent : ∀ u v : Fin m, (D * D) u v + D u v
      = 6 + (if u = v then (12 : ℝ) else 0) - ∑ p, M p u * M p v := by
    intro u v
    by_cases h : u = v
    · subst h
      rw [if_pos rfl]
      have hd := path_mass_diag M D hq u
      linarith
    · rw [if_neg h]
      have he := path_mass_exact M D hq u v h
      linarith
  calc ∑ u ∈ S, ∑ v ∈ S, ((D * D) u v + D u v)
      = ∑ u ∈ S, ∑ v ∈ S,
          ((6 : ℝ) + (if u = v then (12 : ℝ) else 0)
            - ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        exact Finset.sum_congr rfl (fun v _ => hent u v)
    _ = ∑ u ∈ S, ((∑ v ∈ S, (6 : ℝ))
          + (∑ v ∈ S, (if u = v then (12 : ℝ) else 0))
          - ∑ v ∈ S, ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ u ∈ S, (((S.card : ℝ) * 6 + (if u ∈ S then (12 : ℝ) else 0))
          - ∑ v ∈ S, ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq]
    _ = ∑ u ∈ S, (((S.card : ℝ) * 6 + 12)
          - ∑ v ∈ S, ∑ p, M p u * M p v) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [if_pos hu]
    _ = (S.card : ℝ) * ((S.card : ℝ) * 6 + 12)
          - ∑ u ∈ S, ∑ v ∈ S, ∑ p, M p u * M p v := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = 6 * S.card * S.card + 12 * S.card
        - ∑ p, (∑ u ∈ S, M p u) * (∑ u ∈ S, M p u) := by
        have hswap : ∑ u ∈ S, ∑ v ∈ S, ∑ p, M p u * M p v
            = ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ S, M p v) := by
          calc ∑ u ∈ S, ∑ v ∈ S, ∑ p, M p u * M p v
              = ∑ u ∈ S, ∑ p, ∑ v ∈ S, M p u * M p v := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
            _ = ∑ p, ∑ u ∈ S, ∑ v ∈ S, M p u * M p v := Finset.sum_comm
            _ = ∑ p, (∑ u ∈ S, M p u) * (∑ v ∈ S, M p v) := by
                refine Finset.sum_congr rfl (fun p _ => ?_)
                rw [Finset.sum_mul_sum]
        rw [hswap]
        ring

/-- Support: an A-edge whose endpoints are joined by NO two-step walk
forces the endpoints to share exactly five points. -/
theorem a_edge_support {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hq : D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    (u v : Fin m) (huv : u ≠ v)
    (hA : D u v = 1) (hwalk : (D * D) u v = 0) :
    ∑ p, M p u * M p v = 5 := by
  have h := path_mass_exact M D hq u v huv
  rw [hA, hwalk] at h
  linarith

/-- A-EDGE PARITY (over ℤ): at an A-edge the number of common
A-neighbours satisfies (A²)_uv + 1 + (MᵀM)_uv ≡ 0 (mod 2). -/
theorem a_edge_parity {k m : ℕ}
    (Mz : Matrix (Fin k) (Fin m) ℤ) (Dz A B : Matrix (Fin m) (Fin m) ℤ)
    (Jz : Matrix (Fin m) (Fin m) ℤ) (hJ : ∀ u v, Jz u v = 1)
    (hDAB : Dz = A + 2 • B)
    (hq : Dz * Dz + Dz
      = (6 : ℤ) • Jz + (12 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)
        - Mzᵀ * Mz)
    (u v : Fin m) (huv : u ≠ v) (hA : A u v = 1) :
    ((A * A) u v + 1 + (Mzᵀ * Mz) u v) % 2 = 0 := by
  have hexp : Dz * Dz + Dz
      = A * A + A + 2 • (A * B + B * A + 2 • (B * B) + B) := by
    rw [hDAB]
    noncomm_ring
  rw [hexp] at hq
  have h := congrFun (congrFun hq u) v
  have hone : (1 : Matrix (Fin m) (Fin m) ℤ) u v = 0 :=
    Matrix.one_apply_ne huv
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul] at h
  rw [hJ u v, hone] at h
  norm_num at h
  rw [← hA]
  revert h
  generalize (A * A) u v = x
  revert hA
  generalize A u v = y
  generalize (A * B) u v = z1
  generalize (B * A) u v = z2
  generalize (B * B) u v = z3
  generalize B u v = z4
  generalize (Mzᵀ * Mz) u v = t
  intro hA h
  omega

end FloodMoments
