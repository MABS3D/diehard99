/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodBlocksN.lean — GENERAL-SKELETON block extraction (Round 9's porting
theorem, core claims): from the single 33×33 block equation with an
arbitrary skeleton block N,

  hB : Q² + Q − 12·I = 6·J,   Q = [[N + 2I, M], [Mᵀ, D]],

extract the four identities and certify which are N-corrected:

  (1,1)  M·Mᵀ = 6J + 6I − 5N − N²          (N-corrected)
  (1,2)  M·D  = 6J − 3M − N·M              (N-corrected)
  (2,2)  D² + D = 6J + 12I − MᵀM           (N-INDEPENDENT — verbatim)
  rows   M𝟙 = 12·𝟙₆ − N𝟙₆,  D𝟙 = 14·𝟙 − Mᵀ𝟙₆   (D-side N-INDEPENDENT)

Hence the entire walk-bound layer (entrywise bound, no 4-cycles, 3-cycle
disjointness and saturation) and the Rayleigh band port verbatim to all
38 skeletons: their Lean proofs consume exactly the (2,2) identity and
the D-row sums extracted here.  Mirrors FloodBlocks.lean (the N = 0
case).  No sorry, standard axioms only.
-/

import Mathlib

open Matrix

namespace FloodBlocksN

variable {k m : ℕ}

/-- All-ones matrix. -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- The block matrix with skeleton N. -/
def Bmat (N : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (N + (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) M Mᵀ D

def J33 (k m : ℕ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (J (Fin k) (Fin k)) (J (Fin k) (Fin m))
    (J (Fin m) (Fin k)) (J (Fin m) (Fin m))

variable (N : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin m) ℝ)
  (D : Matrix (Fin m) (Fin m) ℝ)

/-- Block-resolved form of Q² + Q − 12I with the skeleton present. -/
theorem Bmat_expand :
    Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = Matrix.fromBlocks
          (N * N + (5 : ℝ) • N + M * Mᵀ - (6 : ℝ) • 1)
          (N * M + (3 : ℝ) • M + M * D)
          (Mᵀ * N + (3 : ℝ) • Mᵀ + D * Mᵀ)
          (Mᵀ * M + D * D + D - (12 : ℝ) • 1) := by
  unfold Bmat
  rw [sub_eq_add_neg, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (N+2I)² + MMᵀ + (N+2I) − 12I = N² + 5N + MMᵀ − 6I
    have h : (N + (2:ℝ) • 1) * (N + (2:ℝ) • 1)
        = N * N + (4:ℝ) • N + (4:ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      norm_num
      module
    rw [h]
    module
  · -- (N+2I)M + MD + M − 0 = NM + 3M + MD
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    simp only [smul_zero, neg_zero, add_zero]
    module
  · -- Mᵀ(N+2I) + DMᵀ + Mᵀ − 0 = MᵀN + 3Mᵀ + DMᵀ
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    simp only [smul_zero, neg_zero, add_zero]
    module
  · module

/-- (1,1): M·Mᵀ = 6J + 6I − 5N − N²  (N-corrected pair counts). -/
theorem block11
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m) :
    M * Mᵀ = (6 : ℝ) • J (Fin k) (Fin k) + (6 : ℝ) • 1
      - (5 : ℝ) • N - N * N := by
  rw [Bmat_expand N M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  have h := hB.1
  have h2 : M * Mᵀ
      = (6:ℝ) • J (Fin k) (Fin k) + (6:ℝ) • 1 - (5:ℝ) • N - N * N := by
    calc M * Mᵀ
        = N * N + (5:ℝ) • N + M * Mᵀ - (6:ℝ) • 1
          - N * N - (5:ℝ) • N + (6:ℝ) • 1 := by module
      _ = (6:ℝ) • J (Fin k) (Fin k) - N * N - (5:ℝ) • N + (6:ℝ) • 1 := by
          rw [h]
      _ = (6:ℝ) • J (Fin k) (Fin k) + (6:ℝ) • 1 - (5:ℝ) • N - N * N := by
          module
  exact h2

/-- (1,2): M·D = 6J − 3M − N·M  (N-corrected local law). -/
theorem block12
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m) :
    M * D = (6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M - N * M := by
  rw [Bmat_expand N M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  have h := hB.2.1
  calc M * D
      = N * M + (3:ℝ) • M + M * D - (3:ℝ) • M - N * M := by module
    _ = (6:ℝ) • J (Fin k) (Fin m) - (3:ℝ) • M - N * M := by rw [h]

/-- (2,2): D² + D = 6J + 12I − MᵀM — \emph{identical to the empty
skeleton}: the entire walk-bound layer ports verbatim. -/
theorem block22
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m) :
    D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M := by
  rw [Bmat_expand N M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  have h := hB.2.2.2
  rw [← h]
  module

/-- Row sums, top half: M𝟙 = 12·𝟙₆ − N𝟙₆ (point degrees shift by the
skeleton degree). -/
theorem row_M
    (hrow : Bmat N M D *ᵥ Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          = Sum.elim (fun _ => (14 : ℝ)) (fun _ => (14 : ℝ))) :
    M *ᵥ (fun _ => (1 : ℝ))
      = (12 : ℝ) • (fun _ => (1 : ℝ)) - N *ᵥ (fun _ => (1 : ℝ)) := by
  unfold Bmat at hrow
  rw [Matrix.fromBlocks_mulVec] at hrow
  funext i
  have h := congrFun hrow (Sum.inl i)
  simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  linarith

/-- Row sums, bottom half: D𝟙 = 14·𝟙 − Mᵀ𝟙₆ — \emph{identical to the
empty skeleton}: 3-cycle saturation's counting ingredient ports. -/
theorem row_D
    (hrow : Bmat N M D *ᵥ Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          = Sum.elim (fun _ => (14 : ℝ)) (fun _ => (14 : ℝ))) :
    D *ᵥ (fun _ => (1 : ℝ))
      = (14 : ℝ) • (fun _ => (1 : ℝ)) - Mᵀ *ᵥ (fun _ => (1 : ℝ)) := by
  unfold Bmat at hrow
  rw [Matrix.fromBlocks_mulVec] at hrow
  funext i
  have h := congrFun hrow (Sum.inr i)
  simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  linarith

end FloodBlocksN

/-!
## The general partner-count law (lem:wtable, Round 30)

From the single 33×33 block equation
  hB : Q² + Q − 12·I = 6·J,   Q = [[N + 2I, M], [Mᵀ, D]],
the (1,2) block gives M·D = 6J − 3M − N·M by `FloodBlocksN.block12`. Its entry at
(point a, block u) reads

  Σ_j M_{aj} D_{ju} = 6 − 3·M_{au} − Σ_p N_{ap} M_{pu} .

With M the 0/1 point–block incidence (column u has label e_u) this is
exactly the partner-count law: the D-mass from block u into the blocks
containing point a equals 6 − 3[a ∈ e_u] − |e_u ∩ N(a)| — for EVERY
skeleton, every point, every block.  The prism w-tables kernel-checked
in FloodCellStructures §1 are instances; the mates-split form of
lem:wtable subtracts the two own-cycle mates (weight 2) from the left
side.  No sorry, standard axioms only.
-/

namespace FloodWLaw

variable {k m : ℕ}

/-- All-ones matrix. -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- The block matrix with skeleton N. -/
def Bmat (N : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (N + (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) M Mᵀ D

def J33 (k m : ℕ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (J (Fin k) (Fin k)) (J (Fin k) (Fin m))
    (J (Fin m) (Fin k)) (J (Fin m) (Fin m))

variable (N : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin m) ℝ)
  (D : Matrix (Fin m) (Fin m) ℝ)

/-- Block-resolved form of Q² + Q − 12I (as in FloodBlocksN). -/
theorem Bmat_expand :
    Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = Matrix.fromBlocks
          (N * N + (5 : ℝ) • N + M * Mᵀ - (6 : ℝ) • 1)
          (N * M + (3 : ℝ) • M + M * D)
          (Mᵀ * N + (3 : ℝ) • Mᵀ + D * Mᵀ)
          (Mᵀ * M + D * D + D - (12 : ℝ) • 1) :=
  FloodBlocksN.Bmat_expand N M D

/-- (1,2): M·D = 6J − 3M − N·M. -/
theorem block12
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m) :
    M * D = (6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M - N * M :=
  FloodBlocksN.block12 N M D hB

/-- THE GENERAL PARTNER-COUNT LAW: the (1,2) entry at (point a,
    block u).  With 0/1 incidences the right side reads
    6 − 3[a ∈ e_u] − |e_u ∩ N(a)|. -/
theorem wlaw_entrywise
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m) (a : Fin k) (u : Fin m) :
    ∑ j, M a j * D j u = 6 - 3 * M a u - ∑ p, N a p * M p u := by
  have h := block12 N M D hB
  have h2 : (M * D) a u
      = ((6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M - N * M) a u := by
    rw [h]
  simpa [Matrix.mul_apply, J, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_one] using h2

/-- packaging with explicit 0/1 skeleton and incidence: the D-mass
    from block u into point a's blocks is an integer determined by
    membership and intersection data alone — the form used by every
    w-table of the campaign. -/
theorem wlaw_integer_form
    (hB : Bmat N M D * Bmat N M D + Bmat N M D - (12 : ℝ) • 1
      = (6 : ℝ) • J33 k m)
    (a : Fin k) (u : Fin m)
    (hM : ∀ p, M p u = 0 ∨ M p u = 1)
    (hN : ∀ p, N a p = 0 ∨ N a p = 1) :
    ∑ j, M a j * D j u
      = 6 - 3 * M a u - ∑ p, if N a p = 1 ∧ M p u = 1 then (1 : ℝ) else 0 := by
  rw [wlaw_entrywise N M D hB a u]
  have hsum : ∑ p, N a p * M p u
      = ∑ p, if N a p = 1 ∧ M p u = 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hN p with h1 | h1 <;> rcases hM p with h2 | h2 <;>
      simp [h1, h2]
  rw [hsum]

end FloodWLaw
