/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.NoncommRing

section

/-!
# Comparing two Gram projections

Two idempotents agree on the sum of their common image and common kernel,
and only there. For self-adjoint projections the dimension of the common
kernel is controlled by the sum of the two images. This bounds the rank of
the difference of the Gram forms obtained by projecting the same vectors.
-/

namespace FloodAsymmetryProjection

open Module Submodule
open LinearMap (BilinForm)

variable {K E W : Type*} [Field K]
variable [AddCommGroup E] [Module K E]
variable [AddCommGroup W] [Module K W]

private theorem fixed_of_mem_range (p : E →ₗ[K] E)
    (hp : ∀ x, p (p x) = p x) {x : E} (hx : x ∈ LinearMap.range p) : p x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact hp y

/-- Agreement of two idempotents is the sum of their common image and common kernel. -/
theorem ker_sub_eq_common_range_sup_common_ker (p q : E →ₗ[K] E)
    (hp : ∀ x, p (p x) = p x) (hq : ∀ x, q (q x) = q x) :
    LinearMap.ker (p - q) =
      (LinearMap.range p ⊓ LinearMap.range q) ⊔ (LinearMap.ker p ⊓ LinearMap.ker q) := by
  ext x
  constructor
  · intro hx
    have he : p x = q x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    apply Submodule.mem_sup.mpr
    refine ⟨p x, ⟨⟨x, rfl⟩, ⟨x, he.symm⟩⟩, x - p x, ⟨?_, ?_⟩, ?_⟩
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, hp, sub_self])
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, he, hq, sub_self])
    · abel
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    apply LinearMap.mem_ker.mpr
    simp only [LinearMap.sub_apply, map_add, fixed_of_mem_range p hp hy.1,
      fixed_of_mem_range q hq hy.2, LinearMap.mem_ker.mp hz.1,
      LinearMap.mem_ker.mp hz.2, add_zero, sub_self]

private theorem ker_eq_orthogonal_range (B : BilinForm K E) (hB : B.Nondegenerate)
    (p : E →ₗ[K] E) (ha : ∀ x y, B (p x) y = B x (p y)) :
    LinearMap.ker p = B.orthogonal (LinearMap.range p) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := hy
    rw [ha z x, hx, map_zero]
  · intro hx
    apply hB.2 (p x)
    intro y
    rw [← ha y x]
    exact hx (p y) ⟨y, rfl⟩

private theorem common_ker_eq_orthogonal_sup (B : BilinForm K E) (hB : B.Nondegenerate)
    (p q : E →ₗ[K] E)
    (ha : ∀ x y, B (p x) y = B x (p y)) (hb : ∀ x y, B (q x) y = B x (q y)) :
    LinearMap.ker p ⊓ LinearMap.ker q =
      B.orthogonal (LinearMap.range p ⊔ LinearMap.range q) := by
  rw [ker_eq_orthogonal_range B hB p ha, ker_eq_orthogonal_range B hB q hb]
  ext x
  constructor
  · intro hx y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    change B (u + v) x = 0
    rw [map_add, LinearMap.add_apply, hx.1 u hu, hx.2 v hv, add_zero]
  · intro hx
    have hp : LinearMap.range p ≤ LinearMap.range p ⊔ LinearMap.range q := le_sup_left
    have hq : LinearMap.range q ≤ LinearMap.range p ⊔ LinearMap.range q := le_sup_right
    exact ⟨fun y hy => hx y (hp hy), fun y hy => hx y (hq hy)⟩

section FiniteDimensional

variable [FiniteDimensional K E]

/-- The dimension of the common image subtracts twice from the rank of the difference. -/
theorem finrank_range_sub_add_twice_intersection
    (B : BilinForm K E) (hB : B.Nondegenerate) (p q : E →ₗ[K] E)
    (hp : ∀ x, p (p x) = p x) (hq : ∀ x, q (q x) = q x)
    (ha : ∀ x y, B (p x) y = B x (p y)) (hb : ∀ x y, B (q x) y = B x (q y)) :
    finrank K (LinearMap.range (p - q)) +
        2 * finrank K (LinearMap.range p ⊓ LinearMap.range q : Submodule K E) =
      finrank K (LinearMap.range p) + finrank K (LinearMap.range q) := by
  have hdisjoint : Disjoint (LinearMap.range p ⊓ LinearMap.range q)
      (LinearMap.ker p ⊓ LinearMap.ker q) := by
    refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    have hx0 : x = 0 :=
      (fixed_of_mem_range p hp hx.1.1).symm.trans (LinearMap.mem_ker.mp hx.2.1)
    rw [hx0]
    exact (⊥ : Submodule K E).zero_mem
  have hker := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range p ⊓ LinearMap.range q) (LinearMap.ker p ⊓ LinearMap.ker q)
  rw [hdisjoint.eq_bot, finrank_bot, add_zero,
    ← ker_sub_eq_common_range_sup_common_ker p q hp hq] at hker
  have horth := B.finrank_add_finrank_orthogonal' (LinearMap.range p ⊔ LinearMap.range q)
  rw [hB.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    ← common_ker_eq_orthogonal_sup B hB p q ha hb] at horth
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p) (LinearMap.range q)
  have htotal := LinearMap.finrank_range_add_finrank_ker (p - q)
  omega

end FiniteDimensional

/-- The form obtained after projecting the first vector of a shared family. -/
def compression (B : BilinForm K E) (m : W →ₗ[K] E) (p : E →ₗ[K] E) :
    BilinForm K W :=
  (m.dualMap.comp B).comp (p.comp m)

section FiniteDimensional

variable [FiniteDimensional K E]

theorem finrank_compression_sub_le
    (B : BilinForm K E) (m : W →ₗ[K] E) (p q : E →ₗ[K] E) :
    finrank K (LinearMap.range (compression B m p - compression B m q)) ≤
      finrank K (LinearMap.range (p - q)) := by
  have hdiff : compression B m p - compression B m q = compression B m (p - q) := by
    ext x y
    change B (p (m x)) (m y) - B (q (m x)) (m y) = B ((p - q) (m x)) (m y)
    simp only [LinearMap.sub_apply, map_sub]
  have hsubset : LinearMap.range ((p - q).comp m) ≤ LinearMap.range (p - q) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨m x, rfl⟩
  rw [hdiff, compression, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono hsubset)

/-- The Gram form difference on the shared family is bounded by the two image dimensions
minus twice the dimension of their intersection. -/
theorem finrank_compression_sub_add_twice_intersection_le
    (B : BilinForm K E) (hB : B.Nondegenerate) (m : W →ₗ[K] E) (p q : E →ₗ[K] E)
    (hp : ∀ x, p (p x) = p x) (hq : ∀ x, q (q x) = q x)
    (ha : ∀ x y, B (p x) y = B x (p y)) (hb : ∀ x y, B (q x) y = B x (q y)) :
    finrank K (LinearMap.range (compression B m p - compression B m q)) +
        2 * finrank K (LinearMap.range p ⊓ LinearMap.range q : Submodule K E) ≤
      finrank K (LinearMap.range p) + finrank K (LinearMap.range q) := by
  rw [← finrank_range_sub_add_twice_intersection B hB p q hp hq ha hb]
  exact Nat.add_le_add_right (finrank_compression_sub_le B m p q) _

end FiniteDimensional

section GramProjection

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Projection onto the image of a family with an invertible Gram form. -/
def gramProjection (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) : E →ₗ[K] E :=
  i.comp (G.symm.toLinearMap.comp (i.dualMap.comp B))

private theorem gramProjection_pair (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v))
    (x : E) (y : V) : B (gramProjection B i G x) (i y) = B x (i y) := by
  let f := i.dualMap (B x)
  calc
    B (gramProjection B i G x) (i y) = G (G.symm f) y := (hG _ _).symm
    _ = f y := by rw [G.apply_symm_apply]
    _ = B x (i y) := rfl

private theorem gramProjection_fixes (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v))
    (v : V) : gramProjection B i G (i v) = i v := by
  change i (G.symm (i.dualMap (B (i v)))) = i v
  have he : i.dualMap (B (i v)) = G v := by
    ext w
    exact (hG v w).symm
  rw [he, G.symm_apply_apply]

theorem range_gramProjection (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v)) :
    LinearMap.range (gramProjection B i G) = LinearMap.range i := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨G.symm (i.dualMap (B x)), rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨i v, gramProjection_fixes B i G hG v⟩

private theorem gramProjection_idempotent (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v))
    (x : E) : gramProjection B i G (gramProjection B i G x) = gramProjection B i G x :=
  gramProjection_fixes B i G hG (G.symm (i.dualMap (B x)))

private theorem gramProjection_selfAdjoint (B : BilinForm K E)
    (hs : ∀ x y, B x y = B y x) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v))
    (x y : E) : B (gramProjection B i G x) y = B x (gramProjection B i G y) := by
  calc
    B (gramProjection B i G x) y = B y (gramProjection B i G x) := hs _ _
    _ = B (gramProjection B i G y) (gramProjection B i G x) :=
      (gramProjection_pair B i G hG y (G.symm (i.dualMap (B x)))).symm
    _ = B (gramProjection B i G x) (gramProjection B i G y) := hs _ _
    _ = B x (gramProjection B i G y) :=
      gramProjection_pair B i G hG x (G.symm (i.dualMap (B y)))

/-- The compression pairs the inverse-Gram lift of the first contact vector
with the second contact vector. In coordinates the matrix is Pᵀ G⁻¹ P. -/
theorem compression_gramProjection_apply (B : BilinForm K E)
    (m : W →ₗ[K] E) (i : V →ₗ[K] E) (G : V ≃ₗ[K] Module.Dual K V) (x y : W) :
    compression B m (gramProjection B i G) x y =
      B (i (G.symm (i.dualMap (B (m x))))) (m y) :=
  rfl

variable [FiniteDimensional K E]

/-- Rank bound in the form used by two overlapping families with invertible Gram forms. -/
theorem finrank_gram_compression_sub_add_twice_intersection_le
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x)
    (m : W →ₗ[K] E) (i : V →ₗ[K] E) (j : V' →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (H : V' ≃ₗ[K] Module.Dual K V')
    (hG : ∀ u v, G u v = B (i u) (i v)) (hH : ∀ u v, H u v = B (j u) (j v)) :
    finrank K (LinearMap.range
        (compression B m (gramProjection B i G) - compression B m (gramProjection B j H))) +
        2 * finrank K (LinearMap.range i ⊓ LinearMap.range j : Submodule K E) ≤
      finrank K (LinearMap.range i) + finrank K (LinearMap.range j) := by
  have hbound := finrank_compression_sub_add_twice_intersection_le B hB m
    (gramProjection B i G) (gramProjection B j H)
    (gramProjection_idempotent B i G hG) (gramProjection_idempotent B j H hH)
    (gramProjection_selfAdjoint B hs i G hG) (gramProjection_selfAdjoint B hs j H hH)
  rw [range_gramProjection B i G hG, range_gramProjection B j H hH] at hbound
  exact hbound

/-- If the overlap is unknown, the sum of the two ranks still bounds the
difference by twice the ambient dimension minus the two local dimensions. -/
theorem finrank_gram_compression_sub_add_local_ranks_le
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x)
    (m : W →ₗ[K] E) (i : V →ₗ[K] E) (j : V' →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (H : V' ≃ₗ[K] Module.Dual K V')
    (hG : ∀ u v, G u v = B (i u) (i v)) (hH : ∀ u v, H u v = B (j u) (j v)) :
    finrank K (LinearMap.range
        (compression B m (gramProjection B i G) - compression B m (gramProjection B j H))) +
        finrank K (LinearMap.range i) + finrank K (LinearMap.range j) ≤
      2 * finrank K E := by
  have hbound := finrank_gram_compression_sub_add_twice_intersection_le B hB hs m i j G H hG hH
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i) (LinearMap.range j)
  have hle := Submodule.finrank_le (LinearMap.range i ⊔ LinearMap.range j : Submodule K E)
  omega

private theorem gramProjection_eq_id_of_full_range (B : BilinForm K E) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v))
    (hfull : finrank K (LinearMap.range i) = finrank K E) :
    gramProjection B i G = LinearMap.id := by
  have hrange : LinearMap.range (gramProjection B i G) = ⊤ := by
    rw [range_gramProjection B i G hG]
    exact Submodule.eq_top_of_finrank_eq hfull
  ext x
  change gramProjection B i G x = x
  apply fixed_of_mem_range _ (gramProjection_idempotent B i G hG)
  rw [hrange]
  exact Submodule.mem_top

/-- In particular, full local spans give the same compressed form for every contact family. -/
theorem gram_compression_eq_of_full_ranges
    (B : BilinForm K E) (m : W →ₗ[K] E) (i : V →ₗ[K] E) (j : V' →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (H : V' ≃ₗ[K] Module.Dual K V')
    (hG : ∀ u v, G u v = B (i u) (i v)) (hH : ∀ u v, H u v = B (j u) (j v))
    (hi : finrank K (LinearMap.range i) = finrank K E)
    (hj : finrank K (LinearMap.range j) = finrank K E) :
    compression B m (gramProjection B i G) = compression B m (gramProjection B j H) := by
  rw [gramProjection_eq_id_of_full_range B i G hG hi,
    gramProjection_eq_id_of_full_range B j H hH hj]

end GramProjection

section RadicalQuotient

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The symmetric form on the quotient by its radical. -/
def radicalQuotient (B : BilinForm K E) (hs : ∀ x y, B x y = B y x) :
    BilinForm K (E ⧸ LinearMap.ker B) :=
  B.liftQ₂ (LinearMap.ker B) (LinearMap.ker B) le_rfl (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    change B y x = 0
    rw [hs y x, LinearMap.mem_ker.mp hx, LinearMap.zero_apply])

@[simp]
theorem radicalQuotient_mkQ (B : BilinForm K E) (hs : ∀ x y, B x y = B y x) (x y : E) :
    radicalQuotient B hs ((LinearMap.ker B).mkQ x) ((LinearMap.ker B).mkQ y) = B x y :=
  rfl

private theorem radicalQuotient_symm (B : BilinForm K E) (hs : ∀ x y, B x y = B y x)
    (x y : E ⧸ LinearMap.ker B) : radicalQuotient B hs x y = radicalQuotient B hs y x := by
  obtain ⟨x, rfl⟩ := (LinearMap.ker B).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (LinearMap.ker B).mkQ_surjective y
  exact hs x y

theorem radicalQuotient_nondegenerate (B : BilinForm K E) (hs : ∀ x y, B x y = B y x) :
    (radicalQuotient B hs).Nondegenerate := by
  have hleft : (radicalQuotient B hs).SeparatingLeft := by
    intro x hx
    obtain ⟨x, rfl⟩ := (LinearMap.ker B).mkQ_surjective x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply LinearMap.mem_ker.mpr
    ext y
    simpa only [radicalQuotient_mkQ, LinearMap.zero_apply] using hx ((LinearMap.ker B).mkQ y)
  exact ⟨hleft, fun x hx => hleft x (fun y => (radicalQuotient_symm B hs x y).trans (hx y))⟩

private theorem compression_gramProjection_radicalQuotient
    (B : BilinForm K E) (hs : ∀ x y, B x y = B y x) (m : W →ₗ[K] E)
    (i : V →ₗ[K] E) (G : V ≃ₗ[K] Module.Dual K V) :
    compression (radicalQuotient B hs) ((LinearMap.ker B).mkQ.comp m)
        (gramProjection (radicalQuotient B hs) ((LinearMap.ker B).mkQ.comp i) G) =
      compression B m (gramProjection B i G) := by
  ext x y
  rfl

private theorem quotient_family_finrank_range
    (B : BilinForm K E) (hs : ∀ x y, B x y = B y x) (i : V →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (hG : ∀ u v, G u v = B (i u) (i v)) :
    finrank K (LinearMap.range ((LinearMap.ker B).mkQ.comp i)) =
      finrank K (LinearMap.range i) := by
  have hiq : Function.Injective ((LinearMap.ker B).mkQ.comp i) := by
    intro x y h
    apply G.injective
    ext z
    rw [hG x z, hG y z]
    exact congrArg (fun v => radicalQuotient B hs v ((LinearMap.ker B).mkQ (i z))) h
  have hi : Function.Injective i :=
    fun _ _ h => hiq (congrArg (LinearMap.ker B).mkQ h)
  exact (LinearEquiv.ofInjective _ hiq).finrank_eq.symm.trans
    (LinearEquiv.ofInjective _ hi).finrank_eq

variable [FiniteDimensional K E]

/-- The ambient bound uses the rank of the original symmetric form and
therefore applies even when the ambient form is singular. -/
theorem finrank_gram_compression_sub_add_local_ranks_le_twice_gram_rank
    (B : BilinForm K E) (hs : ∀ x y, B x y = B y x)
    (m : W →ₗ[K] E) (i : V →ₗ[K] E) (j : V' →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (H : V' ≃ₗ[K] Module.Dual K V')
    (hG : ∀ u v, G u v = B (i u) (i v)) (hH : ∀ u v, H u v = B (j u) (j v)) :
    finrank K (LinearMap.range
        (compression B m (gramProjection B i G) - compression B m (gramProjection B j H))) +
        finrank K (LinearMap.range i) + finrank K (LinearMap.range j) ≤
      2 * finrank K (LinearMap.range B) := by
  let Q := (LinearMap.ker B).mkQ
  let D := radicalQuotient B hs
  have hGi : ∀ u v, G u v = D ((Q.comp i) u) ((Q.comp i) v) := fun u v => hG u v
  have hHj : ∀ u v, H u v = D ((Q.comp j) u) ((Q.comp j) v) := fun u v => hH u v
  have hbound := finrank_gram_compression_sub_add_local_ranks_le D
    (radicalQuotient_nondegenerate B hs) (radicalQuotient_symm B hs)
    (Q.comp m) (Q.comp i) (Q.comp j) G H hGi hHj
  dsimp only [D, Q] at hbound
  rw [compression_gramProjection_radicalQuotient B hs m i G,
    compression_gramProjection_radicalQuotient B hs m j H,
    quotient_family_finrank_range B hs i G hG,
    quotient_family_finrank_range B hs j H hH, B.quotKerEquivRange.finrank_eq] at hbound
  exact hbound

/-- Invertible local Gram forms that attain the ambient Gram rank yield
the same form on any common contact family. -/
theorem gram_compression_eq_of_full_gram_rank
    (B : BilinForm K E) (hs : ∀ x y, B x y = B y x)
    (m : W →ₗ[K] E) (i : V →ₗ[K] E) (j : V' →ₗ[K] E)
    (G : V ≃ₗ[K] Module.Dual K V) (H : V' ≃ₗ[K] Module.Dual K V')
    (hG : ∀ u v, G u v = B (i u) (i v)) (hH : ∀ u v, H u v = B (j u) (j v))
    (hi : finrank K (LinearMap.range i) = finrank K (LinearMap.range B))
    (hj : finrank K (LinearMap.range j) = finrank K (LinearMap.range B)) :
    compression B m (gramProjection B i G) = compression B m (gramProjection B j H) := by
  let Q := (LinearMap.ker B).mkQ
  let D := radicalQuotient B hs
  have hGi : ∀ u v, G u v = D ((Q.comp i) u) ((Q.comp i) v) := fun u v => hG u v
  have hHj : ∀ u v, H u v = D ((Q.comp j) u) ((Q.comp j) v) := fun u v => hH u v
  have hqi : finrank K (LinearMap.range (Q.comp i)) = finrank K (E ⧸ LinearMap.ker B) :=
    (quotient_family_finrank_range B hs i G hG).trans (hi.trans B.quotKerEquivRange.finrank_eq.symm)
  have hqj : finrank K (LinearMap.range (Q.comp j)) = finrank K (E ⧸ LinearMap.ker B) :=
    (quotient_family_finrank_range B hs j H hH).trans (hj.trans B.quotKerEquivRange.finrank_eq.symm)
  have he := gram_compression_eq_of_full_ranges D (Q.comp m) (Q.comp i) (Q.comp j)
    G H hGi hHj hqi hqj
  dsimp only [D, Q] at he
  rw [compression_gramProjection_radicalQuotient B hs m i G,
    compression_gramProjection_radicalQuotient B hs m j H] at he
  exact he

end RadicalQuotient

end FloodAsymmetryProjection
end

section

/-!
# Singular local Gram blocks

A nondegenerate local subspace and an orthogonal isotropic subspace admit
a nondegenerate enlargement that pairs each isotropic direction with a
dual direction. On contacts orthogonal to the isotropic subspace, the
two projections yield the same compressed form.
-/

namespace FloodAsymmetryIsotropic

open Module Submodule FloodAsymmetryProjection
open LinearMap (BilinForm)

noncomputable section

variable {K E W : Type*} [Field K]
variable [AddCommGroup E] [Module K E]
variable [AddCommGroup W] [Module K W]

private theorem exists_complement_inside (A H : Submodule K E) (hAH : A ⊔ H = ⊤) :
    ∃ T : Submodule K E, T ≤ H ∧ IsCompl A T := by
  let A' := A.comap H.subtype
  obtain ⟨T', hT'⟩ := Submodule.exists_isCompl A'
  let T := T'.map H.subtype
  have hT : T ≤ H := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Submodule.mem_map.mp hx
    exact t.property
  refine ⟨T, hT, IsCompl.of_eq ?_ ?_⟩
  · apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hx.2
    have htA : t ∈ A' := hx.1
    have ht0 : t = 0 := by
      have htbot : t ∈ (⊥ : Submodule K H) := hT'.disjoint.le_bot ⟨htA, ht⟩
      simpa using htbot
    simp [ht0]
  · apply top_unique
    intro x hx
    rw [← hAH] at hx
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hz' : (⟨z, hz⟩ : H) ∈ A' ⊔ T' := by rw [hT'.sup_eq_top]; exact mem_top
    obtain ⟨b, hb, t, ht, hbt⟩ := Submodule.mem_sup.mp hz'
    have hsum : (b : E) + (t : E) = z := congrArg (fun v : H => (v : E)) hbt
    refine Submodule.mem_sup.mpr ⟨a + (b : E), A.add_mem ha hb, (t : E), ⟨t, ht, rfl⟩, ?_⟩
    rw [add_assoc, hsum]

section FiniteDimensional

variable [FiniteDimensional K E]

/-- Enlarge by twice the dimension of the isotropic subspace. Within the
enlargement, the orthogonal complement of that isotropic subspace is precisely
the sum of the original local subspace and the isotropic subspace. -/
theorem exists_isotropic_enlargement (B : BilinForm K E) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (U L : Submodule K E) (hU : IsCompl U (B.orthogonal U))
    (hL : L ≤ B.orthogonal U) (hIso : L ≤ B.orthogonal L) :
    ∃ V : Submodule K E,
      U ≤ V ∧ L ≤ V ∧ IsCompl V (B.orthogonal V) ∧
        finrank K V = finrank K U + 2 * finrank K L ∧
        V ⊓ B.orthogonal L = U ⊔ L := by
  have hSymm := LinearMap.BilinForm.isSymm_def.mp hs
  have hULperp : U ≤ B.orthogonal L := by
    intro u hu l hl
    exact (hSymm l u).trans (hL hl u hu)
  have hSum : B.orthogonal L ⊔ B.orthogonal U = ⊤ := by
    apply top_unique
    rw [← hU.sup_eq_top]
    exact sup_le_sup_right hULperp _
  obtain ⟨T, hT, hTcompl⟩ := exists_complement_inside (B.orthogonal L) (B.orthogonal U) hSum
  let V := (U ⊔ L) ⊔ T
  have hULV : U ⊔ L ≤ V := le_sup_left
  have hUV : U ≤ V := le_sup_left.trans hULV
  have hLV : L ≤ V := le_sup_right.trans hULV
  have hTV : T ≤ V := le_sup_right
  have hUL : U ⊔ L ≤ B.orthogonal L := sup_le hULperp hIso
  have hMeet : V ⊓ B.orthogonal L = U ⊔ L := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp hx.1
      have htp : t ∈ B.orthogonal L := by
        simpa using (B.orthogonal L).sub_mem hx.2 (hUL ha)
      have ht0 : t = 0 := by
        have htbot : t ∈ (⊥ : Submodule K E) := hTcompl.disjoint.le_bot ⟨htp, ht⟩
        simpa using htbot
      simpa only [ht0, add_zero] using ha
    · intro x hx
      exact ⟨hULV hx, hUL hx⟩
  have hDisjoint : Disjoint V (B.orthogonal V) := by
    refine disjoint_iff_inf_le.mpr ?_
    intro x hx
    have hxUL : x ∈ U ⊔ L := hMeet ▸
      (show x ∈ V ⊓ B.orthogonal L from ⟨hx.1, B.orthogonal_le hLV hx.2⟩)
    obtain ⟨u, hu, l, hl, rfl⟩ := Submodule.mem_sup.mp hxUL
    have huPerp : u ∈ B.orthogonal U := by
      have hxPerp := B.orthogonal_le hUV hx.2
      simpa using (B.orthogonal U).sub_mem hxPerp (hL hl)
    have hu0 : u = 0 := by
      have hubot : u ∈ (⊥ : Submodule K E) := hU.disjoint.le_bot ⟨hu, huPerp⟩
      simpa using hubot
    rw [hu0, zero_add] at hx ⊢
    have hAll : l ∈ B.orthogonal ⊤ := by
      intro y hy
      rw [← hTcompl.sup_eq_top] at hy
      obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
      change B (a + t) l = 0
      have ha0 : B a l = 0 := (hSymm _ _).trans (ha l hl)
      have ht0 : B t l = 0 := hx.2 t (hTV ht)
      rw [map_add, LinearMap.add_apply, ha0, ht0, add_zero]
    rwa [B.orthogonal_top_eq_bot hB] at hAll
  refine ⟨V, hUV, hLV, (B.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr hDisjoint, ?_, hMeet⟩
  have hDimUL := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [(hU.disjoint.mono_right hL).eq_bot, finrank_bot, add_zero] at hDimUL
  have hDimV := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ L) T
  rw [(hTcompl.disjoint.mono_left hUL).eq_bot, finrank_bot, add_zero] at hDimV
  have hDimT := Submodule.finrank_add_eq_of_isCompl hTcompl
  have hDimL := B.finrank_add_finrank_orthogonal' L
  rw [hB.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at hDimL
  change finrank K ((U ⊔ L) ⊔ T : Submodule K E) = _
  omega

end FiniteDimensional

private theorem projection_preserves_pairing (B : BilinForm K E) {U : Submodule K E}
    (hU : IsCompl U (B.orthogonal U)) (a b : E) (ha : a ∈ U) :
    B a (U.projection (B.orthogonal U) hU b) = B a b := by
  have hzero := (Submodule.sub_projection_mem hU b) a ha
  change B a (b - U.projection (B.orthogonal U) hU b) = 0 at hzero
  rw [map_sub] at hzero
  exact (sub_eq_zero.mp hzero).symm

private theorem projection_selfAdjoint (B : BilinForm K E) (hs : B.IsSymm)
    {U : Submodule K E} (hU : IsCompl U (B.orthogonal U)) (x y : E) :
    B (U.projection (B.orthogonal U) hU x) y =
      B x (U.projection (B.orthogonal U) hU y) := by
  let p := U.projection (B.orthogonal U) hU
  have hSymm := LinearMap.BilinForm.isSymm_def.mp hs
  calc
    B (p x) y = B (p x) (p y) :=
      (projection_preserves_pairing B hU (p x) y (Submodule.projection_apply_mem hU x)).symm
    _ = B (p y) (p x) := hSymm _ _
    _ = B (p y) x :=
      projection_preserves_pairing B hU (p y) x (Submodule.projection_apply_mem hU y)
    _ = B x (p y) := hSymm _ _

/-- Adding the paired directions preserves the form on contacts that
annihilate the isotropic subspace. -/
theorem compression_eq_of_isotropic_enlargement
    (B : BilinForm K E) (m : W →ₗ[K] E) {U L V : Submodule K E}
    (hU : IsCompl U (B.orthogonal U)) (hV : IsCompl V (B.orthogonal V))
    (hUV : U ≤ V) (hLV : L ≤ V) (hL : L ≤ B.orthogonal U)
    (hMeet : V ⊓ B.orthogonal L = U ⊔ L)
    (hm : ∀ x, m x ∈ B.orthogonal L) :
    compression B m (V.projection (B.orthogonal V) hV) =
      compression B m (U.projection (B.orthogonal U) hU) := by
  let p := U.projection (B.orthogonal U) hU
  let q := V.projection (B.orthogonal V) hV
  ext x y
  change B (q (m x)) (m y) = B (p (m x)) (m y)
  have hRes : m x - q (m x) ∈ B.orthogonal V := Submodule.sub_projection_mem hV (m x)
  have hqPerp : q (m x) ∈ B.orthogonal L := by
    simpa using (B.orthogonal L).sub_mem (hm x) (B.orthogonal_le hLV hRes)
  have hqUL : q (m x) ∈ U ⊔ L := hMeet ▸
    (show q (m x) ∈ V ⊓ B.orthogonal L from ⟨Submodule.projection_apply_mem hV _, hqPerp⟩)
  obtain ⟨u, hu, l, hl, hsum⟩ := Submodule.mem_sup.mp hqUL
  have hpRes : p (m x - q (m x)) = 0 :=
    (Submodule.projection_apply_eq_zero_iff hU).mpr (B.orthogonal_le hUV hRes)
  have hpEq : p (m x) = p (q (m x)) := sub_eq_zero.mp (by simpa only [map_sub] using hpRes)
  have hpU : p (m x) = u := by
    rw [hpEq, ← hsum, map_add]
    change U.projection (B.orthogonal U) hU u + U.projection (B.orthogonal U) hU l = u
    rw [Submodule.projection_apply_of_mem_left hU hu,
      Submodule.projection_apply_of_mem_right hU (hL hl), add_zero]
  have hl0 : B l (m y) = 0 := hm y l hl
  rw [← hsum, hpU, map_add, LinearMap.add_apply, hl0, add_zero]

/-- Subtracting the local projection leaves the residual form on the contacts. -/
def residualForm (B : BilinForm K E) (m : W →ₗ[K] E) (U : Submodule K E)
    (hU : IsCompl U (B.orthogonal U)) : BilinForm K W :=
  compression B m LinearMap.id - compression B m (U.projection (B.orthogonal U) hU)

/-- If the local subspaces and the contacts span the ambient space,
pairing with the contacts detects every direction in the isotropic subspace. -/
theorem finrank_contact_pairing_eq_isotropic_dimension (B : BilinForm K E)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (U L : Submodule K E) (m : W →ₗ[K] E)
    (hL : L ≤ B.orthogonal U) (hIso : L ≤ B.orthogonal L)
    (hSpan : (U ⊔ L) ⊔ LinearMap.range m = ⊤) :
    finrank K (LinearMap.range ((m.dualMap.comp B).comp L.subtype)) = finrank K L := by
  have hSymm := LinearMap.BilinForm.isSymm_def.mp hs
  have hi : Function.Injective ((m.dualMap.comp B).comp L.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro l hl
    have hl0 : (l : E) = 0 := by
      apply hB.1
      intro z
      have hz : z ∈ (U ⊔ L) ⊔ LinearMap.range m := by rw [hSpan]; exact mem_top
      obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
      have hx0 : B (l : E) (m x) = 0 :=
        congrArg (fun f : Module.Dual K W => f x) (LinearMap.mem_ker.mp hl)
      rw [map_add, map_add, (hSymm _ _).trans (hL l.property u hu),
        (hSymm _ _).trans (hIso l.property v hv), hx0, add_zero, add_zero]
    have hzero : l = 0 := Subtype.ext hl0
    simp [hzero]
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

section FiniteDimensional

variable [FiniteDimensional K E]

/-- The two enlarged spaces contribute the local dimensions plus twice
the dimensions of the visible radicals to the common-contact rank bound. -/
theorem finrank_compression_sub_add_isotropic_dimensions_le
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : B.IsSymm) (m : W →ₗ[K] E)
    (U₁ L₁ U₂ L₂ : Submodule K E)
    (hU₁ : IsCompl U₁ (B.orthogonal U₁)) (hU₂ : IsCompl U₂ (B.orthogonal U₂))
    (hL₁ : L₁ ≤ B.orthogonal U₁) (hL₂ : L₂ ≤ B.orthogonal U₂)
    (hIso₁ : L₁ ≤ B.orthogonal L₁) (hIso₂ : L₂ ≤ B.orthogonal L₂)
    (hm₁ : ∀ x, m x ∈ B.orthogonal L₁) (hm₂ : ∀ x, m x ∈ B.orthogonal L₂) :
    finrank K (LinearMap.range
        (compression B m (U₁.projection (B.orthogonal U₁) hU₁) -
         compression B m (U₂.projection (B.orthogonal U₂) hU₂))) +
        (finrank K U₁ + 2 * finrank K L₁) + (finrank K U₂ + 2 * finrank K L₂) ≤
      2 * finrank K E := by
  obtain ⟨V₁, hUV₁, hLV₁, hV₁, hDim₁, hMeet₁⟩ :=
    exists_isotropic_enlargement B hB hs U₁ L₁ hU₁ hL₁ hIso₁
  obtain ⟨V₂, hUV₂, hLV₂, hV₂, hDim₂, hMeet₂⟩ :=
    exists_isotropic_enlargement B hB hs U₂ L₂ hU₂ hL₂ hIso₂
  have hc₁ := compression_eq_of_isotropic_enlargement B m hU₁ hV₁ hUV₁ hLV₁ hL₁ hMeet₁ hm₁
  have hc₂ := compression_eq_of_isotropic_enlargement B m hU₂ hV₂ hUV₂ hLV₂ hL₂ hMeet₂ hm₂
  have hbound := finrank_compression_sub_add_twice_intersection_le B hB m
    (V₁.projection (B.orthogonal V₁) hV₁) (V₂.projection (B.orthogonal V₂) hV₂)
    (fun x => Submodule.projection_apply_of_mem_left hV₁ (Submodule.projection_apply_mem hV₁ x))
    (fun x => Submodule.projection_apply_of_mem_left hV₂ (Submodule.projection_apply_mem hV₂ x))
    (projection_selfAdjoint B hs hV₁) (projection_selfAdjoint B hs hV₂)
  rw [hc₁, hc₂, Submodule.range_projection, Submodule.range_projection] at hbound
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have hambient := Submodule.finrank_le (V₁ ⊔ V₂ : Submodule K E)
  omega


private theorem finrank_residualForm_add_isotropic_dimensions (B : BilinForm K E)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (U L : Submodule K E) (m : W →ₗ[K] E)
    (hU : IsCompl U (B.orthogonal U)) (hL : L ≤ B.orthogonal U) (hIso : L ≤ B.orthogonal L)
    (hm : ∀ x, m x ∈ B.orthogonal L)
    (hSpan : B.orthogonal L ≤ (U ⊔ L) ⊔ LinearMap.range m) :
    finrank K (LinearMap.range (residualForm B m U hU)) +
        finrank K U + 2 * finrank K L = finrank K E := by
  obtain ⟨V, hUV, hLV, hV, hDim, hMeet⟩ := exists_isotropic_enlargement B hB hs U L hU hL hIso
  have hc := compression_eq_of_isotropic_enlargement B m hU hV hUV hLV hL hMeet hm
  let D := B.orthogonal V
  let F : W →ₗ[K] D := (D.projectionOnto V hV.symm).comp m
  have hF : Function.Surjective F := by
    intro z
    have hz : (z : E) ∈ B.orthogonal L := B.orthogonal_le hLV z.property
    obtain ⟨a, ha, _, ⟨w, rfl⟩, hSum⟩ := Submodule.mem_sup.mp (hSpan hz)
    refine ⟨w, Subtype.ext ?_⟩
    change D.projection V hV.symm (m w) = (z : E)
    calc
      D.projection V hV.symm (m w) = D.projection V hV.symm (a + m w) := by
        rw [map_add, Submodule.projection_apply_of_mem_right hV.symm (sup_le hUV hLV ha), zero_add]
      _ = (z : E) := by rw [hSum]; exact Submodule.projection_apply_left hV.symm z
  let C := B.restrict D
  have hD : C.Nondegenerate := by
    apply (B.restrict_nondegenerate_iff_isCompl_orthogonal hs.isRefl).mpr
    dsimp only [D]
    rw [B.orthogonal_orthogonal hB hs.isRefl V]
    exact hV.symm
  have hEq : residualForm B m U hU = (F.dualMap.comp C).comp F := by
    unfold residualForm
    rw [← hc]
    ext x y
    change B (m x) (m y) - B (V.projection D hV (m x)) (m y) = B (F x : E) (F y : E)
    have hFx : (F x : E) = m x - V.projection D hV (m x) :=
      Submodule.projection_eq_self_sub_projection hV (m x)
    have hFy : (F y : E) = m y - V.projection D hV (m y) :=
      Submodule.projection_eq_self_sub_projection hV (m y)
    have hzero : B (F x : E) (V.projection D hV (m y)) = 0 :=
      (LinearMap.BilinForm.isSymm_def.mp hs _ _).trans
        ((F x).property _ (Submodule.projection_apply_mem hV (m y)))
    rw [hFy, map_sub, hzero, sub_zero, hFx, map_sub, LinearMap.sub_apply]
  have hi : Function.Injective (F.dualMap.comp C) := by
    intro x y hxy
    apply LinearMap.ker_eq_bot.mp hD.ker_eq_bot
    ext v
    obtain ⟨w, rfl⟩ := hF v
    exact congrArg (fun f : Module.Dual K W => f w) hxy
  have hRank : finrank K (LinearMap.range (residualForm B m U hU)) = finrank K D := by
    rw [hEq, LinearMap.range_comp, LinearMap.range_eq_top.mpr hF, Submodule.map_top]
    exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm
  have hTotal : finrank K V + finrank K D = finrank K E :=
    Submodule.finrank_add_eq_of_isCompl hV
  omega

/-- The exact residual rank after restricting the contacts to the kernel
of their pairing with the isotropic subspace. -/
theorem finrank_residualForm_restrict_add_twice_contact_rank
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (U L : Submodule K E) (m : W →ₗ[K] E)
    (hU : IsCompl U (B.orthogonal U)) (hL : L ≤ B.orthogonal U) (hIso : L ≤ B.orthogonal L)
    (hSpan : (U ⊔ L) ⊔ LinearMap.range m = ⊤) :
    finrank K (LinearMap.range
        (residualForm B (m.domRestrict ((B.orthogonal L).comap m)) U hU)) +
        finrank K U + 2 * finrank K (LinearMap.range ((m.dualMap.comp B).comp L.subtype)) =
      finrank K E := by
  let contactKernel := (B.orthogonal L).comap m
  let f := m.domRestrict contactKernel
  have hUL : U ⊔ L ≤ B.orthogonal L := sup_le
    ((LinearMap.BilinForm.le_orthogonal_orthogonal hs.isRefl).trans (B.orthogonal_le hL)) hIso
  have hCover : B.orthogonal L ≤ (U ⊔ L) ⊔ LinearMap.range f := by
    intro z hz
    have hz' : z ∈ (U ⊔ L) ⊔ LinearMap.range m := by rw [hSpan]; exact mem_top
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz'
    have hx : m x ∈ B.orthogonal L := by
      simpa using (B.orthogonal L).sub_mem hz (hUL ha)
    exact Submodule.mem_sup.mpr ⟨a, ha, m x, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [finrank_contact_pairing_eq_isotropic_dimension B hB hs U L m hL hIso hSpan]
  exact finrank_residualForm_add_isotropic_dimensions B hB hs U L f hU hL hIso
    (fun x => x.property) hCover

/-- Saturation makes the residual vanish on the restricted contacts, even
if the local Gram block had an isotropic radical. -/
theorem residualForm_restrict_eq_zero_of_saturation
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (U L : Submodule K E) (m : W →ₗ[K] E)
    (hU : IsCompl U (B.orthogonal U)) (hL : L ≤ B.orthogonal U) (hIso : L ≤ B.orthogonal L)
    (hSpan : (U ⊔ L) ⊔ LinearMap.range m = ⊤)
    (hFull : finrank K U +
        2 * finrank K (LinearMap.range ((m.dualMap.comp B).comp L.subtype)) = finrank K E) :
    residualForm B (m.domRestrict ((B.orthogonal L).comap m)) U hU = 0 := by
  obtain ⟨V, hUV, hLV, hV, hDim, hMeet⟩ := exists_isotropic_enlargement B hB hs U L hU hL hIso
  rw [finrank_contact_pairing_eq_isotropic_dimension B hB hs U L m hL hIso hSpan] at hFull
  have hTop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hDim.trans hFull)
  have hProj : V.projection (B.orthogonal V) hV = LinearMap.id := by
    ext x
    exact Submodule.projection_apply_of_mem_left hV (by rw [hTop]; exact mem_top)
  let f := m.domRestrict ((B.orthogonal L).comap m)
  have hc := compression_eq_of_isotropic_enlargement B f hU hV hUV hLV hL hMeet
    (fun x => x.property)
  rw [hProj] at hc
  exact sub_eq_zero.mpr hc

end FiniteDimensional

end

end FloodAsymmetryIsotropic
end

section

/-!
# Coordinate forms for a singular local Gram block

The local coordinate map may have a kernel. Its Gram radical maps onto the
radical of the local image. The contact pairing and its kernel are preserved
when passing to that image and when quotienting the ambient radical.
-/

namespace FloodAsymmetryCoordinates

open Module Submodule FloodAsymmetryProjection FloodAsymmetryIsotropic
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {K E X Y : Type*} [Field K]
variable [AddCommGroup E] [Module K E]
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]

/-- The Gram form of the local coordinate family. -/
abbrev coordinateGram (B : BilinForm K E) (i : X →ₗ[K] E) : BilinForm K X :=
  compression B i LinearMap.id

/-- Pair coordinate vectors in the local Gram radical with exterior contacts. -/
def radicalContact (B : BilinForm K E) (i : X →ₗ[K] E) (m : Y →ₗ[K] E) :
    (LinearMap.ker (coordinateGram B i)) →ₗ[K] Module.Dual K Y :=
  ((m.dualMap.comp B).comp i).domRestrict (LinearMap.ker (coordinateGram B i))

/-- Coordinate radical vectors represent exactly the radical of the local image. -/
theorem map_ker_coordinateGram_eq (B : BilinForm K E) (hs : B.IsSymm) (i : X →ₗ[K] E) :
    (LinearMap.ker (coordinateGram B i)).map i =
      LinearMap.range i ⊓ B.orthogonal (LinearMap.range i) := by
  have hSymm := LinearMap.BilinForm.isSymm_def.mp hs
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (hSymm _ _).trans
      (congrArg (fun f : Module.Dual K X => f y) (LinearMap.mem_ker.mp hx))
  · intro hv
    obtain ⟨x, rfl⟩ := hv.1
    refine ⟨x, LinearMap.mem_ker.mpr ?_, rfl⟩
    ext y
    change B (i x) (i y) = 0
    exact (hSymm _ _).trans (hv.2 (i y) ⟨y, rfl⟩)

/-- Eliminating coordinate directions in the kernel of the local map
does not change the image of the contact pairing. -/
theorem range_radicalContact_eq_pairing_on_image
    (B : BilinForm K E) (i : X →ₗ[K] E) (m : Y →ₗ[K] E) :
    LinearMap.range (radicalContact B i m) =
      LinearMap.range ((m.dualMap.comp B).comp ((LinearMap.ker (coordinateGram B i)).map i).subtype) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨i x, ⟨x, x.property, rfl⟩⟩, rfl⟩
  · rintro _ ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The kernel of the transposed contact pairing is the pullback of the
orthogonal complement of the local radical image. -/
theorem ker_flip_radicalContact_eq
    (B : BilinForm K E) (i : X →ₗ[K] E) (m : Y →ₗ[K] E) :
    LinearMap.ker (radicalContact B i m).flip =
      (B.orthogonal ((LinearMap.ker (coordinateGram B i)).map i)).comap m := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hy v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    exact congrArg (fun f : Module.Dual K (LinearMap.ker (coordinateGram B i)) => f ⟨x, hx⟩) hy
  · intro hy
    ext x
    change B (i x) (m y) = 0
    exact hy (i x) ⟨x, x.property, rfl⟩

private theorem coordinate_pivot_isCompl [FiniteDimensional K E]
    (B : BilinForm K E) (hs : B.IsSymm) (i : X →ₗ[K] E)
    (P : Submodule K X) (hP : IsCompl P (LinearMap.ker (coordinateGram B i))) :
    IsCompl (P.map i) (B.orthogonal (P.map i)) := by
  have hSymm := LinearMap.BilinForm.isSymm_def.mp hs
  apply (B.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr
  refine disjoint_iff_inf_le.mpr ?_
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hv.1
  have haKer : a ∈ LinearMap.ker (coordinateGram B i) := by
    apply LinearMap.mem_ker.mpr
    ext y
    have hy : y ∈ P ⊔ LinearMap.ker (coordinateGram B i) := by rw [hP.sup_eq_top]; exact mem_top
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
    have hb0 : B (i a) (i b) = 0 := (hSymm _ _).trans (hv.2 (i b) ⟨b, hb, rfl⟩)
    have hc0 : B (i a) (i c) = 0 := (hSymm _ _).trans
      (congrArg (fun f : Module.Dual K X => f a) (LinearMap.mem_ker.mp hc))
    change B (i a) (i (b + c)) = 0
    rw [map_add, map_add, hb0, hc0, add_zero]
  have ha0 : a = 0 := by
    have habot : a ∈ (⊥ : Submodule K X) := hP.disjoint.le_bot ⟨ha, haKer⟩
    simpa using habot
  simp [ha0]

private theorem finrank_map_coordinate_pivot [FiniteDimensional K X]
    (B : BilinForm K E) (i : X →ₗ[K] E) (P : Submodule K X)
    (hP : IsCompl P (LinearMap.ker (coordinateGram B i))) :
    finrank K (P.map i) = finrank K (LinearMap.range (coordinateGram B i)) := by
  have hi : Function.Injective (i.domRestrict P) := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro a ha
    have hia : i (a : X) = 0 := LinearMap.mem_ker.mp ha
    have haKer : (a : X) ∈ LinearMap.ker (coordinateGram B i) := by
      apply LinearMap.mem_ker.mpr
      ext y
      change B (i (a : X)) (i y) = 0
      simp [hia]
    have habot : (a : X) ∈ (⊥ : Submodule K X) := hP.disjoint.le_bot ⟨a.property, haKer⟩
    have ha0 : (a : X) = 0 := by simpa using habot
    have heq : a = 0 := Subtype.ext ha0
    simp [heq]
  have hdimP := Submodule.finrank_add_eq_of_isCompl hP
  have hdimG := LinearMap.finrank_range_add_finrank_ker (coordinateGram B i)
  rw [← LinearMap.range_domRestrict P i, ← (LinearEquiv.ofInjective _ hi).finrank_eq]
  exact Nat.add_right_cancel (hdimP.trans hdimG.symm)

/-- Exact Schur rank identity stated in terms of the local coordinates,
including a singular or redundant local coordinate family. -/
theorem exists_coordinate_residual_rank [FiniteDimensional K E] [FiniteDimensional K X]
    (B : BilinForm K E) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (i : X →ₗ[K] E) (m : Y →ₗ[K] E) (P : Submodule K X)
    (hP : IsCompl P (LinearMap.ker (coordinateGram B i)))
    (hSpan : LinearMap.range i ⊔ LinearMap.range m = ⊤) :
    ∃ hU : IsCompl (P.map i) (B.orthogonal (P.map i)),
      finrank K (LinearMap.range
          (residualForm B (m.domRestrict (LinearMap.ker (radicalContact B i m).flip)) (P.map i) hU)) +
        finrank K (LinearMap.range (coordinateGram B i)) +
        2 * finrank K (LinearMap.range (radicalContact B i m)) = finrank K E := by
  let U := P.map i
  let L := (LinearMap.ker (coordinateGram B i)).map i
  have hU : IsCompl U (B.orthogonal U) := coordinate_pivot_isCompl B hs i P hP
  have hLocal : U ⊔ L = LinearMap.range i := by
    dsimp only [U, L]
    rw [← Submodule.map_sup, hP.sup_eq_top, Submodule.map_top]
  have hLOrth : L ≤ B.orthogonal (LinearMap.range i) := by
    rw [show L = (LinearMap.ker (coordinateGram B i)).map i from rfl, map_ker_coordinateGram_eq B hs i]
    exact inf_le_right
  have hUS : U ≤ LinearMap.range i := by rw [← hLocal]; exact le_sup_left
  have hLS : L ≤ LinearMap.range i := by rw [← hLocal]; exact le_sup_right
  have hL : L ≤ B.orthogonal U := hLOrth.trans (B.orthogonal_le hUS)
  have hIso : L ≤ B.orthogonal L := hLOrth.trans (B.orthogonal_le hLS)
  have hAll : (U ⊔ L) ⊔ LinearMap.range m = ⊤ := by rw [hLocal]; exact hSpan
  refine ⟨hU, ?_⟩
  have hRank := finrank_residualForm_restrict_add_twice_contact_rank B hB hs U L m hU hL hIso hAll
  dsimp only [U, L] at hRank
  rw [finrank_map_coordinate_pivot B i P hP, ← range_radicalContact_eq_pairing_on_image B i m] at hRank
  rw [ker_flip_radicalContact_eq B i m]
  exact hRank

/-- The ambient form can be singular. The two coordinate forms and the
contact pairing are preserved on its radical quotient. -/
theorem exists_coordinate_residual_rank_mod_radical
    [FiniteDimensional K E] [FiniteDimensional K X]
    (B : BilinForm K E) (hs : ∀ x y, B x y = B y x)
    (i : X →ₗ[K] E) (m : Y →ₗ[K] E) (P : Submodule K X)
    (hP : IsCompl P (LinearMap.ker (coordinateGram B i)))
    (hSpan : LinearMap.range ((LinearMap.ker B).mkQ.comp i) ⊔
      LinearMap.range ((LinearMap.ker B).mkQ.comp m) = ⊤) :
    let Q := (LinearMap.ker B).mkQ
    let D := radicalQuotient B hs
    let U := P.map (Q.comp i)
    ∃ hU : IsCompl U (D.orthogonal U),
      finrank K (LinearMap.range
          (residualForm D ((Q.comp m).domRestrict (LinearMap.ker (radicalContact B i m).flip))
            U hU)) +
        finrank K (LinearMap.range (coordinateGram B i)) +
        2 * finrank K (LinearMap.range (radicalContact B i m)) =
      finrank K (LinearMap.range B) := by
  dsimp only
  let Q := (LinearMap.ker B).mkQ
  let D := radicalQuotient B hs
  have hSymm : D.IsSymm := LinearMap.BilinForm.isSymm_def.mpr (by
    intro x y
    obtain ⟨x, rfl⟩ := (LinearMap.ker B).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (LinearMap.ker B).mkQ_surjective y
    exact hs x y)
  have hP' : IsCompl P (LinearMap.ker (coordinateGram D (Q.comp i))) := hP
  obtain ⟨hU, hRank⟩ := exists_coordinate_residual_rank D (radicalQuotient_nondegenerate B hs)
    hSymm (Q.comp i) (Q.comp m) P hP' hSpan
  refine ⟨hU, ?_⟩
  rw [B.quotKerEquivRange.finrank_eq] at hRank
  exact hRank

/-- The polynomial identity and regularity annihilate the root operator
under the Gram operator. The scalar condition holds for the Conway
Gram over the real field and over the field of order seven. -/
theorem srg_gram_operator_mul_root_eq_zero (A J : Module.End K E) (c : K)
    (hSq : A * A + A = 12 + 2 * J) (hJ : J * A = 14 * J) (hc : c * 18 = 2) :
    (3 - A + (algebraMap K (Module.End K E) c) * J) * (A + 4) = 0 := by
  let d := algebraMap K (Module.End K E) c
  have hd : d * 18 = 2 := by
    simpa only [d, map_mul, map_ofNat] using
      congrArg (algebraMap K (Module.End K E)) hc
  change (3 - A + d * J) * (A + 4) = 0
  calc
    (3 - A + d * J) * (A + 4) = 4 * 3 - (A * A + A) + d * (J * A + 4 * J) := by
      noncomm_ring
    _ = 12 - (A * A + A) + d * (J * A + 4 * J) := by
      have h43 : (4 : Module.End K E) * 3 = 12 := by norm_num
      rw [h43]
    _ = -(2 * J) + d * (18 * J) := by
      rw [hSq, hJ]
      noncomm_ring
    _ = 0 := by rw [← mul_assoc d, hd, neg_add_cancel]

/-- Annihilation in the bilinear-form notation used by the radical quotient. -/
theorem srg_gram_form_comp_root_eq_zero (D : BilinForm K E)
    (A J : Module.End K E) (c : K)
    (hSq : A * A + A = 12 + 2 * J) (hJ : J * A = 14 * J) (hc : c * 18 = 2) :
    LinearMap.comp (LinearMap.comp D (3 - A + (algebraMap K (Module.End K E) c) * J))
      (A + (4 : Module.End K E)) = 0 := by
  rw [LinearMap.comp_assoc]
  change LinearMap.comp D ((3 - A + (algebraMap K (Module.End K E) c) * J) * (A + 4)) = 0
  rw [srg_gram_operator_mul_root_eq_zero A J c hSq hJ hc, LinearMap.comp_zero]

section RootRelations

variable {ι : Type*} [Fintype ι]

/-- From a common-sum system, isolate the sum and then each individual vector. -/
theorem mem_of_rank_one_relations (S : Submodule K E) (v : ι → E) (a : K)
    (ha : a ≠ 0) (hTotalCoeff : a + (Fintype.card ι : K) ≠ 0)
    (h : ∀ j, a • v j + (∑ k, v k) ∈ S) :
    ∀ j, v j ∈ S := by
  let total := ∑ k, v k
  have hSum : (∑ j, (a • v j + total)) ∈ S := S.sum_mem (fun j _ => h j)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, ← add_smul] at hSum
  have hTotal : total ∈ S := by
    have hScaled := S.smul_mem (a + (Fintype.card ι : K))⁻¹ hSum
    rwa [smul_smul, inv_mul_cancel₀ hTotalCoeff, one_smul] at hScaled
  intro j
  have hRow : a • v j + total ∈ S := h j
  have hScaled := S.smul_mem a⁻¹ (S.sub_mem hRow hTotal)
  rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha, one_smul] at hScaled

/-- Root columns whose common-sum relations hold modulo the radical
can be omitted when forming the span of the ambient quotient. -/
theorem quotient_span_of_root_relations
    (B : BilinForm K E) (i : X →ₗ[K] E) (m : Y →ₗ[K] E) (roots : ι → E) (A : E →ₗ[K] E)
    (a : K) (ha : a ≠ 0) (hTotalCoeff : a + (Fintype.card ι : K) ≠ 0)
    (hAnn : LinearMap.comp B A = 0)
    (hRows : ∀ j, A (roots j) - (a • roots j + ∑ k, roots k) ∈ LinearMap.range i)
    (hSpan : Submodule.span K (Set.range roots) ⊔ (LinearMap.range i ⊔ LinearMap.range m) = ⊤) :
    LinearMap.range ((LinearMap.ker B).mkQ.comp i) ⊔
      LinearMap.range ((LinearMap.ker B).mkQ.comp m) = ⊤ := by
  let Q := (LinearMap.ker B).mkQ
  let S := LinearMap.range (Q.comp i)
  let T := LinearMap.range (Q.comp m)
  have hRowsQ : ∀ j, a • Q (roots j) + (∑ k, Q (roots k)) ∈ S := by
    intro j
    have hKer : A (roots j) ∈ LinearMap.ker B := by
      apply LinearMap.mem_ker.mpr
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        congrArg (fun f : E →ₗ[K] Module.Dual K E => f (roots j)) hAnn
    have hZero : Q (A (roots j)) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.ker B)).mpr hKer
    obtain ⟨x, hx⟩ := hRows j
    have hRow : Q (A (roots j) - (a • roots j + ∑ k, roots k)) ∈ S :=
      ⟨x, congrArg Q hx⟩
    rw [map_sub, hZero, map_add, map_smul, map_sum, zero_sub] at hRow
    simpa using S.neg_mem hRow
  have hRoot : ∀ j, Q (roots j) ∈ S :=
    mem_of_rank_one_relations S (fun j => Q (roots j)) a ha hTotalCoeff hRowsQ
  have hMap : (Submodule.span K (Set.range roots)).map Q ≤ S := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hRoot j
  have hAll : (Submodule.span K (Set.range roots)).map Q ⊔ (S ⊔ T) = ⊤ := by
    dsimp only [S, T]
    rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup,
      ← Submodule.map_sup, hSpan, Submodule.map_top,
      LinearMap.range_eq_top.mpr (LinearMap.ker B).mkQ_surjective]
  have hSmall : (Submodule.span K (Set.range roots)).map Q ≤ S ⊔ T :=
    hMap.trans le_sup_left
  rw [sup_eq_right.mpr hSmall] at hAll
  exact hAll

end RootRelations

end

end FloodAsymmetryCoordinates
end
