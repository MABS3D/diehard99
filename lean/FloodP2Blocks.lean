/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodP2Blocks.lean — Round 10 support (the p = 2 involution campaign):
the quotient block laws (i)–(iv) of flood-spectrum.tex, kernel-verified.

For an involutive automorphism σ of a putative srg(99,14,1,2), with fixed
set F and set O of two-element orbits, row-collapse of A² + A = 12I + 2J
along the (equitable) orbit partition gives the block identity

  B̂² + B̂ = 12·I + 2·Ĵ,   B̂ = fromBlocks A_F (2M) Mᵀ (D + diag δ),

where A_F is the fixed subgraph, M ∈ {0,1}^{F×O} (a fixed vertex sees
both or neither vertex of an orbit; its column block is doubled), D the
halved inter-orbit edge counts, δ_u the cross-edge indicator, and Ĵ
carries the column-orbit sizes: fromBlocks J (2J) J (2J).  This identity
is taken as the HYPOTHESIS hB of every theorem below; its derivation
from the 99-vertex srg equation via row-collapse is a paper-level step.

From hB alone, entrywise and exactly (all matrices over ℤ):

  * block22       — walk law, cap 4 (law (i)):
      ((D+Δ)²)ᵤᵥ + Dᵤᵥ = 4 − 2(MᵀM)ᵤᵥ            for u ≠ v
  * block22_diag  — diagonal pinning (law (iv)):
      ((D+Δ)²)ᵤᵤ + Dᵤᵤ + δᵤ = 16 − 2(MᵀM)ᵤᵤ
  * block11       — fixed–fixed law, cap 2 (law (ii)):
      (A_F²)_wz + (A_F)_wz = 2 − 2(MMᵀ)_wz         for w ≠ z
  * block12       — local law, cap 2 (law (iii)):
      (A_F M)_wu + (M(D+Δ))_wu + M_wu = 2

Row-sum identities are NOT derivable from hB (they need the independent
degree hypothesis B̂·𝟙 = 14·𝟙) and are omitted.  Mirrors the fromBlocks
algebra of FloodBlocksN.lean.  No sorry, standard axioms only.
-/

import Mathlib

open Matrix

namespace FloodP2Blocks

variable {F O : Type*} [Fintype F] [Fintype O] [DecidableEq F] [DecidableEq O]

/-- All-ones matrix. -/
def J (a b : Type*) : Matrix a b ℤ := Matrix.of fun _ _ => (1 : ℤ)

@[simp] theorem J_apply {a b : Type*} (i : a) (j : b) : J a b i j = 1 := rfl

/-- The row-collapsed adjacency matrix of an involution quotient:
fixed subgraph `AF`, doubled fixed-to-orbit incidence `2 • M`, halved
inter-orbit weights `D`, and the cross-edge indicator `δ` on the
diagonal of the orbit block. -/
def Bhat (AF : Matrix F F ℤ) (M : Matrix F O ℤ) (D : Matrix O O ℤ)
    (δ : O → ℤ) : Matrix (F ⊕ O) (F ⊕ O) ℤ :=
  Matrix.fromBlocks AF ((2 : ℤ) • M) Mᵀ (D + Matrix.diagonal δ)

/-- The row-collapsed all-ones matrix: each block is weighted by the
column-orbit size (moved orbits contribute two columns). -/
def Jhat (F O : Type*) : Matrix (F ⊕ O) (F ⊕ O) ℤ :=
  Matrix.fromBlocks (J F F) ((2 : ℤ) • J F O) (J O F) ((2 : ℤ) • J O O)

variable (AF : Matrix F F ℤ) (M : Matrix F O ℤ) (D : Matrix O O ℤ)
  (δ : O → ℤ)

omit [DecidableEq F] in
/-- Block-resolved form of B̂² + B̂. -/
theorem Bhat_expand :
    Bhat AF M D δ * Bhat AF M D δ + Bhat AF M D δ
      = Matrix.fromBlocks
          (AF * AF + AF + (2 : ℤ) • (M * Mᵀ))
          ((2 : ℤ) • (AF * M)
            + (2 : ℤ) • (M * (D + Matrix.diagonal δ)) + (2 : ℤ) • M)
          (Mᵀ * AF + (D + Matrix.diagonal δ) * Mᵀ + Mᵀ)
          ((2 : ℤ) • (Mᵀ * M)
            + (D + Matrix.diagonal δ) * (D + Matrix.diagonal δ)
            + (D + Matrix.diagonal δ)) := by
  unfold Bhat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul]; module
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · module
  · rw [Matrix.mul_smul]

omit [Fintype F] [Fintype O] in
/-- Block-resolved form of the right-hand side 12I + 2Ĵ. -/
theorem rhs_expand :
    (12 : ℤ) • (1 : Matrix (F ⊕ O) (F ⊕ O) ℤ) + (2 : ℤ) • Jhat F O
      = Matrix.fromBlocks
          ((12 : ℤ) • (1 : Matrix F F ℤ) + (2 : ℤ) • J F F)
          ((4 : ℤ) • J F O)
          ((2 : ℤ) • J O F)
          ((12 : ℤ) • (1 : Matrix O O ℤ) + (4 : ℤ) • J O O) := by
  unfold Jhat
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- Law (i), the walk law with cap 4: for distinct moved orbits u, v,
((D+Δ)²)ᵤᵥ + Dᵤᵥ = 4 − 2(MᵀM)ᵤᵥ — two-step orbit walks plus adjacency
are pinned by the common fixed neighbours. -/
theorem block22
    (hB : Bhat AF M D δ * Bhat AF M D δ + Bhat AF M D δ
      = (12 : ℤ) • (1 : Matrix (F ⊕ O) (F ⊕ O) ℤ) + (2 : ℤ) • Jhat F O) :
    ∀ u v : O, u ≠ v →
      ((D + Matrix.diagonal δ) * (D + Matrix.diagonal δ)) u v + D u v
        = 4 - 2 * (Mᵀ * M) u v := by
  intro u v huv
  rw [Bhat_expand AF M D δ, rhs_expand, Matrix.fromBlocks_inj] at hB
  have h := congrFun (congrFun hB.2.2.2 u) v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_apply,
    Matrix.one_apply_ne huv, Matrix.diagonal_apply_ne δ huv,
    mul_zero, mul_one, add_zero, zero_add] at h
  linarith

/-- Law (iv), the diagonal pinning: for every moved orbit u,
((D+Δ)²)ᵤᵤ + Dᵤᵤ + δᵤ = 16 − 2(MᵀM)ᵤᵤ — every weight profile is pinned
by the fixed-neighbour count and the cross-edge indicator. -/
theorem block22_diag
    (hB : Bhat AF M D δ * Bhat AF M D δ + Bhat AF M D δ
      = (12 : ℤ) • (1 : Matrix (F ⊕ O) (F ⊕ O) ℤ) + (2 : ℤ) • Jhat F O) :
    ∀ u : O,
      ((D + Matrix.diagonal δ) * (D + Matrix.diagonal δ)) u u + D u u + δ u
        = 16 - 2 * (Mᵀ * M) u u := by
  intro u
  rw [Bhat_expand AF M D δ, rhs_expand, Matrix.fromBlocks_inj] at hB
  have h := congrFun (congrFun hB.2.2.2 u) u
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_apply,
    Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one] at h
  linarith

/-- Law (ii), the fixed–fixed law with cap 2: for distinct fixed
vertices w, z, (A_F²)_wz + (A_F)_wz = 2 − 2(MMᵀ)_wz — forcing the
fixed-or-swapped dichotomy and the λ = 1 closure. -/
theorem block11
    (hB : Bhat AF M D δ * Bhat AF M D δ + Bhat AF M D δ
      = (12 : ℤ) • (1 : Matrix (F ⊕ O) (F ⊕ O) ℤ) + (2 : ℤ) • Jhat F O) :
    ∀ w z : F, w ≠ z →
      (AF * AF) w z + AF w z = 2 - 2 * (M * Mᵀ) w z := by
  intro w z hwz
  rw [Bhat_expand AF M D δ, rhs_expand, Matrix.fromBlocks_inj] at hB
  have h := congrFun (congrFun hB.1 w) z
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_apply,
    Matrix.one_apply_ne hwz, mul_zero, mul_one, zero_add] at h
  linarith

/-- Law (iii), the local law with cap 2: for every fixed vertex w and
moved orbit u, (A_F M)_wu + (M(D+Δ))_wu + M_wu = 2.  (The raw (1,2)
block equation reads 2·LHS = 4; the factor 2 cancels over ℤ.) -/
theorem block12
    (hB : Bhat AF M D δ * Bhat AF M D δ + Bhat AF M D δ
      = (12 : ℤ) • (1 : Matrix (F ⊕ O) (F ⊕ O) ℤ) + (2 : ℤ) • Jhat F O) :
    ∀ (w : F) (u : O),
      (AF * M) w u + (M * (D + Matrix.diagonal δ)) w u + M w u = 2 := by
  intro w u
  rw [Bhat_expand AF M D δ, rhs_expand, Matrix.fromBlocks_inj] at hB
  have h := congrFun (congrFun hB.2.1 w) u
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J_apply,
    mul_one] at h
  linarith

end FloodP2Blocks

#print axioms FloodP2Blocks.block22
#print axioms FloodP2Blocks.block22_diag
#print axioms FloodP2Blocks.block11
#print axioms FloodP2Blocks.block12
