/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodCharacterBlocks

/-! Invariant subspaces and eigenvector transfer in the character block.
No diagonalization, K3,3 gain classification, or eigenvalue multiplicity
is assumed to have been formalized by these statements.
-/

open Matrix

namespace FloodCharacterSpectrum

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]

theorem adjoint_intertwining (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ) (hG : G.IsHermitian) (hF : F.IsHermitian)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1) :
    F * Y.conjTranspose = -(Y.conjTranspose * G) := by
  have hm := (FloodCharacterBlocks.block_equations G Y F h).2.1
  have ha := congrArg Matrix.conjTranspose hm
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    hF.eq, hG.eq] using ha

theorem kernel_invariant (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : B → ℂ) (hv : Y *ᵥ v = 0) : Y *ᵥ (F *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, (FloodCharacterBlocks.block_equations G Y F h).2.1,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, neg_zero]

theorem kernel_polynomial (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : B → ℂ) (hv : Y *ᵥ v = 0) :
    F *ᵥ (F *ᵥ v) + F *ᵥ v = (12:ℂ) • v := by
  have he := congrArg (fun T : Matrix B B ℂ => T *ᵥ v)
    (FloodCharacterBlocks.block_equations G Y F h).2.2
  simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hv, Matrix.mulVec_zero, sub_zero] using he

/-- Every eigenvalue on ker Y is one of the two roots 3,-4. -/
theorem kernel_eigenvalue (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : B → ℂ) (hv : Y *ᵥ v = 0) (hn : v ≠ 0)
    (μ : ℂ) (heig : F *ᵥ v = μ • v) : μ = 3 ∨ μ = -4 := by
  have he := kernel_polynomial G Y F h v hv
  rw [heig, Matrix.mulVec_smul, heig, smul_smul] at he
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hn
  have hei := congrFun he i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hei
  have hp : ((μ-3)*(μ+4)) * v i = 0 := by linear_combination hei
  have hz : (μ-3)*(μ+4) = 0 := (mul_eq_zero.mp hp).resolve_right hi
  rcases mul_eq_zero.mp hz with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · right
    linear_combination hz

theorem eigenvector_transfer (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ) (hG : G.IsHermitian) (hF : F.IsHermitian)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : P → ℂ) (μ : ℂ) (hv : G *ᵥ v = μ • v) :
    F *ᵥ (Y.conjTranspose *ᵥ v) = (-μ) • (Y.conjTranspose *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, adjoint_intertwining G Y F hG hF h,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  simp

theorem gram_eigenvector (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : P → ℂ) (μ : ℂ) (hv : G *ᵥ v = μ • v) :
    Y *ᵥ (Y.conjTranspose *ᵥ v) = (12 + μ - μ * μ) • v := by
  rw [Matrix.mulVec_mulVec, (FloodCharacterBlocks.block_equations G Y F h).1,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem transferred_vector_nonzero (G : Matrix P P ℂ) (Y : Matrix P B ℂ)
    (F : Matrix B B ℂ)
    (h : FloodCharacterBlocks.H G Y F * FloodCharacterBlocks.H G Y F +
      FloodCharacterBlocks.H G Y F = (12:ℂ) • 1)
    (v : P → ℂ) (μ : ℂ) (hv : G *ᵥ v = μ • v) (hn : v ≠ 0)
    (hμ : 12 + μ - μ * μ ≠ 0) : Y.conjTranspose *ᵥ v ≠ 0 := by
  intro hy
  have he := gram_eigenvector G Y F h v μ hv
  rw [hy, Matrix.mulVec_zero] at he
  rcases smul_eq_zero.mp he.symm with he | he
  · exact hμ he
  · exact hn he

end FloodCharacterSpectrum

#print axioms FloodCharacterSpectrum.kernel_eigenvalue
#print axioms FloodCharacterSpectrum.eigenvector_transfer
