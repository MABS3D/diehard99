/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodBlocks.lean — TIER-2 INSTANTIATION CORE for the flood (t = 6) quotient
of srg(99,14,1,2).

The bridge theorems in FloodBridges.lean (quotient_gives_G_bound,
entanglement_from_quotient, lemma7_from_quotient, alternation_forcing) consume
the four quotient identities

  (Q1)  D² + D = 6·J₂₇ + 12·I − MᵀM
  (Q2)  M·D = 6·J₆ₓ₂₇ − 3·M              (action form: M(Dv) = 6⟨𝟙,v⟩𝟙₆ − 3Mv)
  (Q3)  M𝟙 = 12·𝟙₆,  D𝟙 = 14·𝟙 − Mᵀ𝟙₆
  (Q4)  J *ᵥ v = ⟨𝟙,v⟩·𝟙  and the cardinalities ⟨𝟙,𝟙⟩ = 27, ⟨𝟙₆,𝟙₆⟩ = 6

as separate hypotheses.  This file closes that hypothesis layer down to the
actual combinatorial input: the SINGLE 33×33 block-matrix equation

  hB   :  B² + B − 12·I₃₃ = 6·J₃₃,     B = [[2I, M], [Mᵀ, D]]
  hrow :  B·𝟙₃₃ = 14·𝟙₃₃

— i.e. "the quotient matrix B is a 33-vertex srg(99,14,1,2)-quotient
certificate".  Everything below is pure fromBlocks algebra; k and m are kept
general (k = 6, m = 27 in the application).  No analysis, no sorry, no axioms.
-/

import Mathlib

open Matrix

namespace FloodBlocks

variable {k m : ℕ}

/-- All-ones matrix of arbitrary rectangular shape. -/
def J (a b : Type*) : Matrix a b ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- The 33×33 flood block matrix  B = [[2I, M], [Mᵀ, D]]  (k = 6, m = 27 in
the application: 2I is the fixed-cell block, D the 27×27 quotient matrix). -/
def Bmat (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) M Mᵀ D

/-- The all-ones 33×33 matrix, in block form. -/
def J33 (k m : ℕ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (J (Fin k) (Fin k)) (J (Fin k) (Fin m))
    (J (Fin m) (Fin k)) (J (Fin m) (Fin m))

variable (M : Matrix (Fin k) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)

/-- Block-resolved form of B² + B − 12·I.  Pure `fromBlocks` algebra:
`fromBlocks_multiply` for the square, `fromBlocks_one/smul/neg/add` for the
scalar part, then per-block smul/mul normalization. -/
theorem Bmat_expand :
    Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1
      = Matrix.fromBlocks
          (M * Mᵀ - (6 : ℝ) • 1)
          (M * D + (3 : ℝ) • M)
          (D * Mᵀ + (3 : ℝ) • Mᵀ)
          (Mᵀ * M + D * D + D - (12 : ℝ) • 1) := by
  unfold Bmat
  rw [sub_eq_add_neg, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (2I)(2I) + MMᵀ + 2I − 12I = MMᵀ − 6I
    rw [smul_mul_assoc, one_mul]
    module
  · -- (2I)M + MD + M − 0 = MD + 3M
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp only [smul_zero, neg_zero, add_zero]
    module
  · -- Mᵀ(2I) + DMᵀ + Mᵀ − 0 = DMᵀ + 3Mᵀ
    rw [Matrix.mul_smul, Matrix.mul_one]
    simp only [smul_zero, neg_zero, add_zero]
    module
  · -- MᵀM + D² + D − 12I  (already in final form)
    module

/-- (1,1) block of hB:  M·Mᵀ = 6·J + 6·I.  (Gram identity of the six cell
rows: row norms² = 12, pairwise inner products = 6.) -/
theorem block11
    (hB : Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1 = (6 : ℝ) • J33 k m) :
    M * Mᵀ = (6 : ℝ) • J (Fin k) (Fin k) + (6 : ℝ) • 1 := by
  rw [Bmat_expand M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  have h := hB.1
  rw [sub_eq_iff_eq_add] at h
  exact h

/-- (1,2) block of hB:  M·D = 6·J − 3·M   (matrix form of Q2). -/
theorem block12
    (hB : Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1 = (6 : ℝ) • J33 k m) :
    M * D = (6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M := by
  rw [Bmat_expand M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  exact eq_sub_iff_add_eq.mpr hB.2.1

/-- (2,1) block of hB:  D·Mᵀ = 6·J − 3·Mᵀ  (transpose companion of block12,
extracted independently — no symmetry hypothesis needed). -/
theorem block21
    (hB : Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1 = (6 : ℝ) • J33 k m) :
    D * Mᵀ = (6 : ℝ) • J (Fin m) (Fin k) - (3 : ℝ) • Mᵀ := by
  rw [Bmat_expand M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  exact eq_sub_iff_add_eq.mpr hB.2.2.1

/-- (2,2) block of hB:  D² + D = 6·J + 12·I − Mᵀ·M   (Q1, the quotient
identity — the exact `hquot` consumed by `quotient_gives_G_bound` and
`entanglement_from_quotient` in FloodBridges.lean). -/
theorem block22
    (hB : Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1 = (6 : ℝ) • J33 k m) :
    D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
      + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M := by
  rw [Bmat_expand M D] at hB
  unfold J33 at hB
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
  have h := hB.2.2.2
  rw [← h]
  module

/-- Top half of the row hypothesis:  M·𝟙 = 12·𝟙₆   (Q3, first equation —
the exact `hM1` consumed by `alternation_forcing`/`lemma7_from_quotient`). -/
theorem row_M
    (hrow : Bmat M D *ᵥ Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          = Sum.elim (fun _ => (14 : ℝ)) (fun _ => (14 : ℝ))) :
    M *ᵥ (fun _ => (1 : ℝ)) = (12 : ℝ) • (fun _ => (1 : ℝ)) := by
  unfold Bmat at hrow
  rw [Matrix.fromBlocks_mulVec] at hrow
  funext i
  have h := congrFun hrow (Sum.inl i)
  simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_one] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  linarith

/-- Bottom half of the row hypothesis:  D·𝟙 = 14·𝟙 − Mᵀ·𝟙₆   (Q3, second
equation — the exact `hD1` consumed by `alternation_forcing`, with
`mvec := Mᵀ *ᵥ 𝟙₆` so that `hmdef` is `rfl`). -/
theorem row_D
    (hrow : Bmat M D *ᵥ Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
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

/-- Action of the all-ones block:  J *ᵥ v = ⟨𝟙, v⟩ • 𝟙   (Q4 — the exact `hJ`
consumed by `quotient_gives_G_bound`; stated for any rectangular shape so it
serves both the m×m and the k×m block). -/
theorem J_mulVec {a b : ℕ} (v : Fin b → ℝ) :
    J (Fin a) (Fin b) *ᵥ v
      = ((fun _ => (1 : ℝ)) ⬝ᵥ v) • (fun _ => (1 : ℝ)) := by
  funext i
  simp [J, Matrix.mulVec, dotProduct]

/-- Cardinality dot products:  ⟨𝟙ₐ, 𝟙ₐ⟩ = a   (Q4 — gives `h27` at a = 27 and
`h6` at a = 6). -/
theorem ones_dot (a : ℕ) :
    (fun _ : Fin a => (1 : ℝ)) ⬝ᵥ (fun _ => (1 : ℝ)) = (a : ℝ) := by
  simp [dotProduct]

/-- Bridge-format corollary of block12:  M(Dv) = 6⟨𝟙,v⟩·𝟙₆ − 3·Mv for every v
(Q2 in action form — the exact `hMD` consumed by `alternation_forcing` and
`lemma7_from_quotient`). -/
theorem MD_action
    (h12 : M * D = (6 : ℝ) • J (Fin k) (Fin m) - (3 : ℝ) • M)
    (v : Fin m → ℝ) :
    M *ᵥ (D *ᵥ v)
      = (6 * ((fun _ => (1 : ℝ)) ⬝ᵥ v)) • (fun _ => (1 : ℝ))
        - (3 : ℝ) • (M *ᵥ v) := by
  rw [mulVec_mulVec, h12, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, J_mulVec, smul_smul]

/-- TIER-2 PACKAGE: from the single 33×33 equation hB and the row equation
hrow, ALL quotient identities consumed by the FloodBridges theorems, bundled.
The hypothesis layer of every bridge theorem now rests on hB/hrow alone. -/
theorem tier2_instantiation
    (hB : Bmat M D * Bmat M D + Bmat M D - (12 : ℝ) • 1 = (6 : ℝ) • J33 k m)
    (hrow : Bmat M D *ᵥ Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          = Sum.elim (fun _ => (14 : ℝ)) (fun _ => (14 : ℝ))) :
    (D * D + D = (6 : ℝ) • J (Fin m) (Fin m)
        + (12 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - Mᵀ * M)
    ∧ (∀ v : Fin m → ℝ, J (Fin m) (Fin m) *ᵥ v
        = ((fun _ => (1 : ℝ)) ⬝ᵥ v) • (fun _ => (1 : ℝ)))
    ∧ M *ᵥ (fun _ => (1 : ℝ)) = (12 : ℝ) • (fun _ => (1 : ℝ))
    ∧ D *ᵥ (fun _ => (1 : ℝ))
        = (14 : ℝ) • (fun _ => (1 : ℝ)) - Mᵀ *ᵥ (fun _ => (1 : ℝ))
    ∧ ∀ v : Fin m → ℝ, M *ᵥ (D *ᵥ v)
        = (6 * ((fun _ => (1 : ℝ)) ⬝ᵥ v)) • (fun _ => (1 : ℝ))
          - (3 : ℝ) • (M *ᵥ v) :=
  ⟨block22 M D hB, fun v => J_mulVec v, row_M M D hrow, row_D M D hrow,
    MD_action M D (block12 M D hB)⟩

/-!
### Output → consumer map (FloodBridges.lean, namespace FloodBridges)

With k := 6, m := 27, ones := (fun _ => 1), ones6 := (fun _ => 1),
mvec := Mᵀ *ᵥ ones6:

* `block22`  ⟶ `hquot` of `quotient_gives_G_bound` and
  `entanglement_from_quotient`   (D² + D = 6J + 12I − MᵀM, with
  J := FloodBlocks.J (Fin 27) (Fin 27)).
* `J_mulVec` ⟶ `hJ` of `quotient_gives_G_bound` and
  `entanglement_from_quotient`   (J *ᵥ v = ⟨𝟙,v⟩ • 𝟙).
* `row_M`    ⟶ `hM1` of `alternation_forcing` / `lemma7_from_quotient`
  (M𝟙 = 12·𝟙₆).
* `row_D`    ⟶ `hD1` of `alternation_forcing` / `lemma7_from_quotient`
  (D𝟙 = 14·𝟙 − mvec; `hmdef` becomes `rfl` at mvec := Mᵀ *ᵥ 𝟙₆).
* `MD_action` (via `block12`) ⟶ `hMD` of `alternation_forcing` /
  `lemma7_from_quotient`   (M(Dv) = 6⟨𝟙,v⟩𝟙₆ − 3Mv).
* `ones_dot 27` / `ones_dot 6` ⟶ `h27` / `h6` of `alternation_forcing` /
  `lemma7_from_quotient` (after `Nat.cast` evaluation).
* `block11` (M Mᵀ = 6J + 6I) is the Gram identity of the six cell rows —
  recorded for the trace/Bessel side; not consumed by the current bridges.
* `hD : D.IsSymm` is NOT needed for any extraction above; the bridges take it
  directly as a hypothesis about D itself.
-/

end FloodBlocks
