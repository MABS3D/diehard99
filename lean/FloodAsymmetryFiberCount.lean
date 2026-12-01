import FloodAsymmetryFiberCover

/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/


/-!
# Recovering omitted matchings in the four-sheet exterior cover

A rectangular block of a binary idempotent is determined by its adjacent
blocks when the two diagonal restrictions square to zero. The two-step
paths through other blocks supply the known terms in the idempotent identity.
-/

namespace FloodAsymmetryFiberCount

open Matrix
open scoped BigOperators

private abbrev F₂ := ZMod 2

variable {V : Type*} [Fintype V]

private theorem binary_add_self (x : F₂) : x + x = 0 := by
  rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]

private theorem rectangle_add_self {U W : Type*} (X : Matrix U W F₂) : X + X = 0 := by
  ext i j
  exact binary_add_self (X i j)

/-- Agreement of the two-step terms outside the indicated sides forces
agreement on the rectangle itself. On the rectangle the difference satisfies
\(X = NX + XM\), where the operator on the right squares to zero. -/
theorem agree_on_rectangle_of_local_products (S T : Finset V)
    (A B : Matrix V V F₂) (hA : A * A = A) (hB : B * B = B)
    (hS : let N := A.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val); N * N = 0)
    (hT : let N := B.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val); N * N = 0)
    (hLeftTerm : ∀ (i : ↥S) (j : ↥T) k, k ∉ S →
      A i.val k * (A k j.val - B k j.val) = 0)
    (hRightTerm : ∀ (i : ↥S) (j : ↥T) k, k ∉ T →
      (A i.val k - B i.val k) * B k j.val = 0) :
    ∀ (i : ↥S) (j : ↥T), A i.val j.val = B i.val j.val := by
  let D := A - B
  let X := D.submatrix (fun i : ↥S => i.val) (fun j : ↥T => j.val)
  let N := A.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
  let M := B.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)
  have hDiff : A * D + D * B = D := by
    calc
      _ = A * A - B * B := by dsimp [D]; noncomm_ring
      _ = D := by rw [hA, hB]
  have restrict_sum (U : Finset V) (f : V → F₂) (hf : ∀ k ∉ U, f k = 0) :
      (∑ k, f k) = ∑ k : ↥U, f k.val := by
    rw [Finset.sum_coe_sort U f]
    exact (Finset.sum_subset (Finset.subset_univ U) (fun k _ hk => hf k hk)).symm
  have hLeft (i : ↥S) (j : ↥T) : (A * D) i.val j.val = (N * X) i j :=
    restrict_sum S _ (hLeftTerm i j)
  have hRight (i : ↥S) (j : ↥T) : (D * B) i.val j.val = (X * M) i j :=
    restrict_sum T _ (hRightTerm i j)
  have hStep : X = N * X + X * M := by
    ext i j
    have h := congrArg (fun E : Matrix V V F₂ => E i.val j.val) hDiff
    simpa only [Matrix.add_apply, hLeft i j, hRight i j, X, Matrix.submatrix_apply] using h.symm
  have hX : X = 0 := calc
    X = N * X + X * M := hStep
    _ = N * (N * X + X * M) + (N * X + X * M) * M :=
      congrArg (fun Y => N * Y + Y * M) hStep
    _ = (N * N) * X + ((N * X) * M + (N * X) * M) + X * (M * M) := by
      simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
      abel
    _ = 0 := by rw [show N * N = 0 from hS, show M * M = 0 from hT,
      rectangle_add_self, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  intro i j
  exact sub_eq_zero.mp (congrArg (fun Y : Matrix ↥S ↥T F₂ => Y i j) hX)

/-- Pairing equal rows by a fixed-point-free involution makes a symmetric
binary matrix square to zero. For a union of squares, the involution exchanges
opposite vertices in each square. -/
theorem square_zero_of_paired_rows {U : Type*} [Fintype U]
    (N : Matrix U U F₂) (hSymm : Nᵀ = N) (mate : U → U)
    (hMate : Function.Involutive mate) (hFree : ∀ i, mate i ≠ i)
    (hRow : ∀ i j, N (mate i) j = N i j) :
    N * N = 0 := by
  have hCol (i j : U) : N i (mate j) = N i j := calc
    _ = N (mate j) i := congrArg (fun C : Matrix U U F₂ => C (mate j) i) hSymm
    _ = N j i := hRow j i
    _ = _ := (congrArg (fun C : Matrix U U F₂ => C j i) hSymm).symm
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_ninvolution mate (fun k => ?_) (fun k _ => hFree k)
    (fun _ => Finset.mem_univ _) hMate
  rw [hCol, hRow, binary_add_self]

attribute [local instance] FloodAsymmetryRankReduction.adjacencyDecidable

/-- A square-to-square adjacency in a Conway graph is determined by the
two-step paths through the other blocks and the two diagonal restrictions. -/
theorem conway_agree_on_rectangle [DecidableEq V] (S T : Finset V) (G H : SimpleGraph V)
    (hG : G.IsSRGWith 99 14 1 2) (hH : H.IsSRGWith 99 14 1 2)
    (hS : let N := (G.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
          N * N = 0)
    (hT : let N := (H.adjMatrix F₂).submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)
          N * N = 0)
    (hLeft : ∀ (i : ↥S) (j : ↥T) k, k ∉ S → G.Adj i.val k →
      (G.Adj k j.val ↔ H.Adj k j.val))
    (hRight : ∀ (i : ↥S) (j : ↥T) k, k ∉ T → H.Adj k j.val →
      (G.Adj i.val k ↔ H.Adj i.val k)) :
    ∀ (i : ↥S) (j : ↥T), G.Adj i.val j.val ↔ H.Adj i.val j.val := by
  intro i j
  have hEntry := agree_on_rectangle_of_local_products S T (G.adjMatrix F₂) (H.adjMatrix F₂)
    (FloodAsymmetryRankReduction.adjMatrix_mul_self_mod_two G hG)
    (FloodAsymmetryRankReduction.adjMatrix_mul_self_mod_two H hH) hS hT
    (fun a b k hk => by
      by_cases ha : G.Adj a.val k
      · simp [SimpleGraph.adjMatrix_apply, hLeft a b k hk ha]
      · simp [SimpleGraph.adjMatrix_apply, ha])
    (fun a b k hk => by
      by_cases hb : H.Adj k b.val
      · simp [SimpleGraph.adjMatrix_apply, hRight a b k hk hb]
      · simp [SimpleGraph.adjMatrix_apply, hb]) i j
  by_cases hg : G.Adj i.val j.val <;> by_cases hh : H.Adj i.val j.val <;>
    simp [SimpleGraph.adjMatrix_apply, hg, hh] at hEntry ⊢

/-- Omit a matching if it joins the two distinguished groups in different
squares or if both squares avoid those groups. The square indices are disjoint
when this rule is applied. -/
def omitted (g h : Fin 7) (I J : Finset (Fin 7)) : Prop :=
  (g ∈ I ∧ h ∈ J) ∨ (h ∈ I ∧ g ∈ J) ∨
    (g ∉ I ∧ h ∉ I ∧ g ∉ J ∧ h ∉ J)

/-- A triangle on disjoint square indices contains exactly one omitted edge.
Two different indices cannot share a group, and the triangle uses six groups. -/
theorem exactly_one_omitted_in_triangle {g h : Fin 7} (hgh : g ≠ h)
    {I J K : Finset (Fin 7)} (hI : I.card = 2) (hJ : J.card = 2) (hK : K.card = 2)
    (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K) :
    (omitted g h I J ∧ ¬omitted g h I K ∧ ¬omitted g h J K) ∨
    (omitted g h I K ∧ ¬omitted g h I J ∧ ¬omitted g h J K) ∨
    (omitted g h J K ∧ ¬omitted g h I J ∧ ¬omitted g h I K) := by
  have hSeen : g ∈ I ∨ g ∈ J ∨ g ∈ K ∨ h ∈ I ∨ h ∈ J ∨ h ∈ K := by
    by_contra! hMiss
    have hSix : (I ∪ J ∪ K).card = 6 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩),
        Finset.card_union_of_disjoint hIJ, hI, hJ, hK]
    have hSub : I ∪ J ∪ K ⊆ (Finset.univ : Finset (Fin 7)) \ {g, h} := by
      intro i hi
      simp only [Finset.mem_union] at hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> tauto
    have hCard := Finset.card_le_card hSub
    rw [hSix, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hgh,
      Finset.card_univ, Fintype.card_fin] at hCard
    omega
  simp only [Finset.disjoint_left] at hIJ hIK hJK
  unfold omitted
  grind

section Counting

open FloodAsymmetryFiberCover (disjointGroupPairs mem_disjointGroupPairs card_disjointGroupPairs)

noncomputable section

/-- The two fan groups of an exterior square. -/
abbrev SquareIndex := ↥((Finset.univ : Finset (Fin 7)).powersetCard 2)

theorem card_squareIndex_val (I : SquareIndex) : I.val.card = 2 :=
  (Finset.mem_powersetCard.mp I.property).2

private def squareIndex (I : Finset (Fin 7)) (hI : I.card = 2) : SquareIndex :=
  ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩⟩

/-- A disjoint pair of square indices with a chosen direction. -/
abbrev DirectedEdge := {p : SquareIndex × SquareIndex // Disjoint p.1.val p.2.val}

abbrev DirectedEdge.source (e : DirectedEdge) : SquareIndex := e.val.1

abbrev DirectedEdge.target (e : DirectedEdge) : SquareIndex := e.val.2

private def reverseEdge (e : DirectedEdge) : DirectedEdge :=
  ⟨(e.target, e.source), e.property.symm⟩

theorem omitted_symm {g h : Fin 7} {I J : Finset (Fin 7)} (ho : omitted g h I J) :
    omitted g h J I := by
  simp only [omitted] at ho ⊢
  tauto

private def edgeWithTarget :
    DirectedEdge ≃ (Σ I : SquareIndex, ↥(disjointGroupPairs I.val)) where
  toFun e := ⟨e.source, ⟨e.target.val, (mem_disjointGroupPairs _ _).mpr
    ⟨card_squareIndex_val e.target, e.property.symm⟩⟩⟩
  invFun p :=
    let h := (mem_disjointGroupPairs _ _).mp p.2.property
    ⟨(p.1, squareIndex p.2.val h.1), h.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_directedEdge : Nat.card DirectedEdge = 210 := by
  classical
  rw [Nat.card_congr edgeWithTarget, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hTargets (I : SquareIndex) : (disjointGroupPairs I.val).card = 10 := by
    norm_num [card_disjointGroupPairs, card_squareIndex_val, Nat.choose_two_right]
  norm_num [Fintype.card_coe, hTargets, Nat.choose_two_right]

private abbrev OrderedTriangle := {p : SquareIndex × SquareIndex × SquareIndex //
  Disjoint p.1.val p.2.1.val ∧ Disjoint p.1.val p.2.2.val ∧ Disjoint p.2.1.val p.2.2.val}

private def firstEdge (t : OrderedTriangle) : DirectedEdge :=
  ⟨(t.val.1, t.val.2.1), t.property.1⟩

private def rotateTriangle : Equiv.Perm OrderedTriangle where
  toFun t := ⟨(t.val.2.1, t.val.2.2, t.val.1),
    t.property.2.2, t.property.1.symm, t.property.2.1.symm⟩
  invFun t := ⟨(t.val.2.2, t.val.1, t.val.2.1),
    t.property.2.1.symm, t.property.2.2.symm, t.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def thirdSquares (e : DirectedEdge) : Finset (Finset (Fin 7)) :=
  disjointGroupPairs (e.source.val ∪ e.target.val)

private theorem card_thirdSquares (e : DirectedEdge) : (thirdSquares e).card = 3 := by
  unfold thirdSquares
  rw [card_disjointGroupPairs, Finset.card_union_of_disjoint e.property]
  norm_num [card_squareIndex_val, Nat.choose_two_right]

private def triangleWithThird (P : DirectedEdge → Prop) :
    {t : OrderedTriangle // P (firstEdge t)} ≃
      (Σ e : {e : DirectedEdge // P e}, ↥(thirdSquares e.val)) where
  toFun t := ⟨⟨firstEdge t.val, t.property⟩, ⟨t.val.val.2.2.val,
    (mem_disjointGroupPairs _ _).mpr ⟨card_squareIndex_val t.val.val.2.2,
      Finset.disjoint_union_right.mpr ⟨t.val.property.2.1.symm, t.val.property.2.2.symm⟩⟩⟩⟩
  invFun p :=
    let h := (mem_disjointGroupPairs _ _).mp p.2.property
    let hDis := Finset.disjoint_union_right.mp h.2
    ⟨⟨(p.1.val.source, p.1.val.target, squareIndex p.2.val h.1),
      p.1.val.property, hDis.1.symm, hDis.2.symm⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_triangles_on (P : DirectedEdge → Prop) :
    Nat.card {t : OrderedTriangle // P (firstEdge t)} =
      3 * Nat.card {e : DirectedEdge // P e} := by
  classical
  rw [Nat.card_congr (triangleWithThird P), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.card_eq_fintype_card]
  simp [Fintype.card_coe, card_thirdSquares, Nat.mul_comm]

private theorem card_orderedTriangle : Nat.card OrderedTriangle = 630 := by
  have h := card_triangles_on (fun _ => True)
  rwa [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : OrderedTriangle => trivial)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : DirectedEdge => trivial)), card_directedEdge] at h

private def omitEdge (g h : Fin 7) (e : DirectedEdge) : Prop :=
  omitted g h e.source.val e.target.val

private theorem card_omitted_directedEdge {g h : Fin 7} (hgh : g ≠ h) :
    Nat.card {e : DirectedEdge // omitEdge g h e} = 70 := by
  classical
  let used (t : OrderedTriangle) : ℕ := if omitEdge g h (firstEdge t) then 1 else 0
  have hPoint (t : OrderedTriangle) :
      used t + used (rotateTriangle t) + used (rotateTriangle (rotateTriangle t)) = 1 := by
    have hOne := exactly_one_omitted_in_triangle hgh
      (card_squareIndex_val t.val.1) (card_squareIndex_val t.val.2.1) (card_squareIndex_val t.val.2.2)
      t.property.1 t.property.2.1 t.property.2.2
    have hSwap : omitted g h t.val.2.2.val t.val.1.val ↔ omitted g h t.val.1.val t.val.2.2.val :=
      ⟨omitted_symm, omitted_symm⟩
    rcases hOne with ⟨h₁, h₂, h₃⟩ | ⟨h₂, h₁, h₃⟩ | ⟨h₃, h₁, h₂⟩ <;>
      simp [used, rotateTriangle, firstEdge, omitEdge, hSwap, h₁, h₂, h₃]
  have hCard : Nat.card OrderedTriangle = 3 * (∑ t : OrderedTriangle, used t) := calc
    _ = ∑ _t : OrderedTriangle, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
    _ = ∑ t : OrderedTriangle, (used t + used (rotateTriangle t) +
        used (rotateTriangle (rotateTriangle t))) :=
      Finset.sum_congr rfl (fun t _ => (hPoint t).symm)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp rotateTriangle used,
        show (∑ t, used (rotateTriangle (rotateTriangle t))) = ∑ t, used t from
          Equiv.sum_comp (rotateTriangle.trans rotateTriangle) used]
      omega
  have hCount : (∑ t : OrderedTriangle, used t) =
      Nat.card {t : OrderedTriangle // omitEdge g h (firstEdge t)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.sum_boole (R := ℕ) (fun t => omitEdge g h (firstEdge t)) Finset.univ
  rw [card_orderedTriangle, hCount, card_triangles_on] at hCard
  omega

/-- The retained edges with both directions present. -/
abbrev RetainedDirectedEdge (g h : Fin 7) :=
  {e : DirectedEdge // ¬ omitted g h e.source.val e.target.val}

private theorem card_retained_directedEdge {g h : Fin 7} (hgh : g ≠ h) :
    Nat.card (RetainedDirectedEdge g h) = 140 := by
  classical
  have hCount := Nat.card_congr (Equiv.sumCompl (omitEdge g h))
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, card_omitted_directedEdge hgh, card_directedEdge] at hCount
  exact Nat.add_left_cancel (show 70 + Nat.card (RetainedDirectedEdge g h) = 70 + 140 from hCount)

private def squareKey : SquareIndex ≃ Fin (Fintype.card SquareIndex) := Fintype.equivFin _

private theorem not_disjoint_self (I : SquareIndex) : ¬Disjoint I.val I.val := by
  intro h
  have hc := card_squareIndex_val I
  rw [disjoint_self.mp h] at hc
  change (∅ : Finset (Fin 7)).card = 2 at hc
  simp at hc

private theorem squareKey_ne (e : DirectedEdge) : squareKey e.source ≠ squareKey e.target := by
  intro h
  have he := congrArg Subtype.val (squareKey.injective h)
  have hd : Disjoint e.source.val e.target.val := e.property
  exact not_disjoint_self e.target (he ▸ hd)

/-- One canonical direction per retained edge. -/
abbrev RetainedEdge (g h : Fin 7) :=
  {e : RetainedDirectedEdge g h // squareKey e.val.source < squareKey e.val.target}

private def reverseRetained (g h : Fin 7) : Equiv.Perm (RetainedDirectedEdge g h) where
  toFun e := ⟨reverseEdge e.val, fun ho => e.property (omitted_symm ho)⟩
  invFun e := ⟨reverseEdge e.val, fun ho => e.property (omitted_symm ho)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_retainedEdge {g h : Fin 7} (hgh : g ≠ h) :
    Nat.card (RetainedEdge g h) = 70 := by
  classical
  let positive (e : RetainedDirectedEdge g h) := squareKey e.val.source < squareKey e.val.target
  have hEq := Nat.card_congr (Equiv.subtypeEquiv (reverseRetained g h)
    (show ∀ e, (¬positive e) ↔ positive (reverseRetained g h e) from fun e =>
      not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left (squareKey_ne e.val).symm))))
  have hSum := Nat.card_congr (Equiv.sumCompl positive)
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hEq, card_retained_directedEdge hgh] at hSum
  change Nat.card (RetainedEdge g h) + Nat.card (RetainedEdge g h) = 140 at hSum
  omega

/-- The restricted table of permutations between four-point squares. -/
abbrev MatchingCode (g h : Fin 7) := RetainedEdge g h → Equiv.Perm (Fin 4)

theorem card_matchingCode {g h : Fin 7} (hgh : g ≠ h) : Nat.card (MatchingCode g h) = 24 ^ 70 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_retainedEdge hgh]
  norm_num [Nat.factorial]

end

end Counting

section Encoding

noncomputable section

variable [DecidableEq V]

/-- The vertices assigned to a square by a fixed rooted labelling. -/
def verticesOfSquare (location : V → Option SquareIndex) (I : SquareIndex) : Finset V :=
  Finset.univ.filter (fun x => location x = some I)

omit [DecidableEq V] in
@[simp] theorem mem_verticesOfSquare (location : V → Option SquareIndex) (I : SquareIndex) (x : V) :
    x ∈ verticesOfSquare location I ↔ location x = some I := by
  simp [verticesOfSquare]

/-- A completion of one frame fixes every adjacency except between disjoint
squares. The unfixed blocks are perfect matchings. -/
structure HasSquareMatchings (location : V → Option SquareIndex) (R G : SimpleGraph V) : Prop where
  srg : G.IsSRGWith 99 14 1 2
  fixed : ∀ u v, (¬ ∃ I J, location u = some I ∧ location v = some J ∧ Disjoint I.val J.val) →
    (G.Adj u v ↔ R.Adj u v)
  same_or_disjoint : ∀ {u v I J}, location u = some I → location v = some J → G.Adj u v →
    I = J ∨ Disjoint I.val J.val
  matching : ∀ {I J}, Disjoint I.val J.val → ∀ u : ↥(verticesOfSquare location I),
    ∃! v : ↥(verticesOfSquare location J), G.Adj u.val v.val

omit [Fintype V] [DecidableEq V] in
private theorem no_disjoint_squares_of_same {location : V → Option SquareIndex}
    {u v : V} {I : SquareIndex} (hu : location u = some I) (hv : location v = some I) :
    ¬ ∃ A B, location u = some A ∧ location v = some B ∧ Disjoint A.val B.val := by
  simpa [hu, hv] using not_disjoint_self I

omit [DecidableEq V] in
private theorem same_square_adjacency {location : V → Option SquareIndex} {R G : SimpleGraph V}
    (hG : HasSquareMatchings location R G) (I : SquareIndex) :
    let S := verticesOfSquare location I
    (G.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val) =
      (R.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val) := by
  ext u v
  have hDis := no_disjoint_squares_of_same
    ((mem_verticesOfSquare location I u.val).mp u.property)
    ((mem_verticesOfSquare location I v.val).mp v.property)
  simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, hG.fixed u.val v.val hDis]

/-- Equality on the retained matchings forces equality on the whole frame. -/
theorem eq_of_agree_on_retained {location : V → Option SquareIndex} {R G H : SimpleGraph V}
    {g h : Fin 7} (hgh : g ≠ h)
    (hG : HasSquareMatchings location R G) (hH : HasSquareMatchings location R H)
    (hZero : ∀ I, let S := verticesOfSquare location I
      let C := (R.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
      C * C = 0)
    (hAgree : ∀ e : RetainedEdge g h, ∀ (u : ↥(verticesOfSquare location e.val.val.source))
      (v : ↥(verticesOfSquare location e.val.val.target)), G.Adj u.val v.val ↔ H.Adj u.val v.val) :
    G = H := by
  let missing (u v : V) := ∃ I J, location u = some I ∧ location v = some J ∧
    Disjoint I.val J.val ∧ omitted g h I.val J.val
  have known (u v : V) (hv : ¬ missing u v) : G.Adj u v ↔ H.Adj u v := by
    by_cases hCross : ∃ I J, location u = some I ∧ location v = some J ∧ Disjoint I.val J.val
    · obtain ⟨I, J, hu, hw, hDis⟩ := hCross
      let e : RetainedDirectedEdge g h := ⟨⟨(I, J), hDis⟩, fun ho => hv ⟨I, J, hu, hw, hDis, ho⟩⟩
      let x : ↥(verticesOfSquare location I) := ⟨u, (mem_verticesOfSquare ..).mpr hu⟩
      let y : ↥(verticesOfSquare location J) := ⟨v, (mem_verticesOfSquare ..).mpr hw⟩
      rcases lt_or_gt_of_ne (squareKey_ne e.val) with hp | hp
      · exact hAgree ⟨e, hp⟩ x y
      · exact (G.adj_comm u v).trans ((hAgree ⟨reverseRetained g h e, hp⟩ y x).trans (H.adj_comm v u))
    · exact (hG.fixed u v hCross).trans (hH.fixed u v hCross).symm
  have path_known {L : SimpleGraph V} (hL : HasSquareMatchings location R L)
      {I J : SquareIndex} (hDis : Disjoint I.val J.val) (hIJ : omitted g h I.val J.val)
      {u v k : V} (hu : location u = some I) (hv : location v = some J)
      (hk : k ∉ verticesOfSquare location I) (huk : L.Adj u k) : ¬ missing k v := by
    rintro ⟨K, J', hK, hJ', hKJ, hO⟩
    have hJ : J' = J := Option.some.inj (hJ'.symm.trans hv)
    subst J'
    rcases hL.same_or_disjoint hu hK huk with he | hIK
    · subst K
      exact hk ((mem_verticesOfSquare ..).mpr hK)
    · have hOne := exactly_one_omitted_in_triangle hgh
        (card_squareIndex_val I) (card_squareIndex_val J) (card_squareIndex_val K)
        hDis hIK hKJ.symm
      rcases hOne with ht | ht | ht
      · exact ht.2.2 (omitted_symm hO)
      · exact ht.2.1 hIJ
      · exact ht.2.1 hIJ
  ext u v
  by_cases hm : missing u v
  · obtain ⟨I, J, hu, hv, hDis, hIJ⟩ := hm
    refine conway_agree_on_rectangle (verticesOfSquare location I) (verticesOfSquare location J)
      G H hG.srg hH.srg ?_ ?_ ?_ ?_ ⟨u, (mem_verticesOfSquare ..).mpr hu⟩
      ⟨v, (mem_verticesOfSquare ..).mpr hv⟩
    · dsimp only
      rw [same_square_adjacency hG I]
      exact hZero I
    · dsimp only
      rw [same_square_adjacency hH J]
      exact hZero J
    · intro x y k hk hxk
      exact known k y.val (path_known hG hDis hIJ ((mem_verticesOfSquare ..).mp x.property)
        ((mem_verticesOfSquare ..).mp y.property) hk hxk)
    · intro x y k hk hky
      have hkx := path_known hH hDis.symm (omitted_symm hIJ)
        ((mem_verticesOfSquare ..).mp y.property) ((mem_verticesOfSquare ..).mp x.property) hk hky.symm
      exact (G.adj_comm x.val k).trans ((known k x.val hkx).trans (H.adj_comm k x.val))
  · exact known u v hm

private def squareMatching {location : V → Option SquareIndex} {R G : SimpleGraph V}
    (hG : HasSquareMatchings location R G) {I J : SquareIndex} (hIJ : Disjoint I.val J.val) :
    ↥(verticesOfSquare location I) ≃ ↥(verticesOfSquare location J) where
  toFun u := (hG.matching hIJ u).exists.choose
  invFun v := (hG.matching hIJ.symm v).exists.choose
  left_inv u := by
    let v := (hG.matching hIJ u).exists.choose
    have hAdj : G.Adj u.val v.val := (hG.matching hIJ u).exists.choose_spec
    exact ((hG.matching hIJ.symm v).unique hAdj.symm
      (hG.matching hIJ.symm v).exists.choose_spec).symm
  right_inv v := by
    let u := (hG.matching hIJ.symm v).exists.choose
    have hAdj : G.Adj v.val u.val := (hG.matching hIJ.symm v).exists.choose_spec
    exact ((hG.matching hIJ u).unique hAdj.symm (hG.matching hIJ u).exists.choose_spec).symm

omit [DecidableEq V] in
private theorem adj_iff_squareMatching {location : V → Option SquareIndex} {R G : SimpleGraph V}
    (hG : HasSquareMatchings location R G) {I J : SquareIndex} (hIJ : Disjoint I.val J.val)
    (u : ↥(verticesOfSquare location I)) (v : ↥(verticesOfSquare location J)) :
    G.Adj u.val v.val ↔ squareMatching hG hIJ u = v := by
  have hChosen : G.Adj u.val (squareMatching hG hIJ u).val :=
    (hG.matching hIJ u).exists.choose_spec
  exact ⟨fun h => (hG.matching hIJ u).unique hChosen h,
    fun h => h ▸ hChosen⟩

private def numberSquare {location : V → Option SquareIndex}
    (hFour : ∀ I, (verticesOfSquare location I).card = 4) (I : SquareIndex) :
    ↥(verticesOfSquare location I) ≃ Fin 4 :=
  (Fintype.equivFin _).trans (finCongr ((Fintype.card_coe _).trans (hFour I)))

/-- Read the retained matchings after numbering each square by four positions. -/
def encodeMatchings {location : V → Option SquareIndex} {R : SimpleGraph V}
    (hFour : ∀ I, (verticesOfSquare location I).card = 4) (g h : Fin 7)
    (G : {G : SimpleGraph V // HasSquareMatchings location R G}) : MatchingCode g h := fun e =>
  ((numberSquare hFour e.val.val.source).symm.trans
    (squareMatching G.property e.val.val.property)).trans (numberSquare hFour e.val.val.target)

theorem encodeMatchings_injective {location : V → Option SquareIndex} {R : SimpleGraph V}
    (hFour : ∀ I, (verticesOfSquare location I).card = 4)
    (hZero : ∀ I, let S := verticesOfSquare location I
      let C := (R.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
      C * C = 0)
    {g h : Fin 7} (hgh : g ≠ h) : Function.Injective (encodeMatchings (R := R) hFour g h) := by
  intro G H he
  apply Subtype.ext
  apply eq_of_agree_on_retained hgh G.property H.property hZero
  intro e u v
  have readAdj (L : {G : SimpleGraph V // HasSquareMatchings location R G}) :
      L.val.Adj u.val v.val ↔
        encodeMatchings hFour g h L e (numberSquare hFour e.val.val.source u) =
          numberSquare hFour e.val.val.target v := by
    simp only [encodeMatchings, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    exact adj_iff_squareMatching L.property e.val.val.property u v
  exact (readAdj G).trans (by rw [he]; exact (readAdj H).symm)

theorem card_completions_of_squareFrame_le {location : V → Option SquareIndex} {R : SimpleGraph V}
    (hFour : ∀ I, (verticesOfSquare location I).card = 4)
    (hZero : ∀ I, let S := verticesOfSquare location I
      let C := (R.adjMatrix F₂).submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
      C * C = 0) :
    Nat.card {G : SimpleGraph V // HasSquareMatchings location R G} ≤ 24 ^ 70 := by
  have hgh : (0 : Fin 7) ≠ 1 := by decide
  exact (Nat.card_le_card_of_injective _ (encodeMatchings_injective hFour hZero hgh)).trans_eq
    (card_matchingCode hgh)

end

end Encoding

/-- The arithmetic for 70 matchings and the fan orderings of one root. -/
theorem card_lt_of_normalized_matching_bound (n : ℕ)
    (h : n * (2 ^ 7 * Nat.factorial 7) ≤ 24 ^ 70) : n < 639 * 10 ^ 88 := by
  have hNum : (24 : ℕ) ^ 70 < (639 * 10 ^ 88) * (2 ^ 7 * Nat.factorial 7) := by
    norm_num [Nat.factorial]
  exact Nat.lt_of_mul_lt_mul_right (h.trans_lt hNum)

end FloodAsymmetryFiberCount

/-!
## Counting asymmetric classes with a fan-pair root

Normalize one admissible root from each class onto a common reference.
Exterior relabelling carries the square labels by the fan-group permutation,
so the normalized graphs have the fixed square frame required by the
70-matching encoding.
-/

namespace FloodAsymmetryFiberClassCount

open Matrix FloodAsymmetryClassCount FloodAsymmetryFiberCount FloodAsymmetryFiberCover
open FloodAsymmetryRootCount FloodAsymmetryRootFrame
open FloodAsymmetryFiberRank (ClassesWithFanPairRoot)

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] FloodAsymmetryRankReduction.adjacencyDecidable

variable (K : SimpleGraph V) (z : V) (hK : K.IsSRGWith 99 14 1 2)

private def outerIndex (u : Outer K z) : SquareIndex :=
  ⟨labelGroups K z hK u, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, card_labelGroups K z hK u⟩⟩

private def location (u : V) : Option SquareIndex :=
  if hu : u ∈ exterior K z then some (outerIndex K z hK ⟨u, hu⟩) else none

private theorem location_eq_some {u : V} {I : SquareIndex} :
    location K z hK u = some I ↔ ∃ hu : u ∈ exterior K z,
      labelGroups K z hK ⟨u, hu⟩ = I.val := by
  by_cases hu : u ∈ exterior K z
  · rw [location, dif_pos hu]
    exact ⟨fun h => ⟨hu, congrArg Subtype.val (Option.some.inj h)⟩,
      fun ⟨_, h⟩ => congrArg some (Subtype.ext h)⟩
  · simp [location, hu]

private theorem location_outer (u : Outer K z) :
    location K z hK u.val = some (outerIndex K z hK u) :=
  (location_eq_some K z hK).mpr ⟨u.property, rfl⟩

private def frameSquareEquiv (I : SquareIndex) :
    ↥(block K z hK I.val) ≃ ↥(verticesOfSquare (location K z hK) I) where
  toFun u := ⟨u.val.val, (mem_verticesOfSquare ..).mpr ((location_eq_some K z hK).mpr
    ⟨u.val.property, (mem_block K z hK ..).mp u.property⟩)⟩
  invFun u :=
    let h := (location_eq_some K z hK).mp ((mem_verticesOfSquare ..).mp u.property)
    ⟨⟨u.val, h.choose⟩, (mem_block K z hK ..).mpr h.choose_spec⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem card_frameSquare (I : SquareIndex) :
    (verticesOfSquare (location K z hK) I).card = 4 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (frameSquareEquiv K z hK I), Fintype.card_coe]
  exact card_block K z hK (card_squareIndex_val I)

private theorem square_zero (hM : FollowsFanPairs K z hK) (I : SquareIndex) :
    let S := verticesOfSquare (location K z hK) I
    let C := (K.adjMatrix (ZMod 2)).submatrix (fun u : ↥S => u.val) (fun v : ↥S => v.val)
    C * C = 0 := by
  obtain ⟨e, he⟩ := block_induces_square K z hK hM (card_squareIndex_val I)
  dsimp only
  let S := verticesOfSquare (location K z hK) I
  let C := (K.adjMatrix (ZMod 2)).submatrix (fun u : ↥S => u.val) (fun v : ↥S => v.val)
  let coord := e.trans (frameSquareEquiv K z hK I)
  let flip (p : Bool × Bool) : Bool × Bool := (!p.1, !p.2)
  let mate (u : ↥S) := coord (flip (coord.symm u))
  have hSymm : Cᵀ = C := by simp only [C, Matrix.transpose_submatrix, K.transpose_adjMatrix]
  apply square_zero_of_paired_rows C hSymm mate
  · intro u
    simp [mate, flip]
  · intro u hu
    have h := congrArg (fun v : ↥S => (coord.symm v).1) hu
    simp only [mate, Equiv.symm_apply_apply, flip] at h
    exact Bool.not_ne_self _ h
  · intro u v
    obtain ⟨p, rfl⟩ := coord.surjective u
    obtain ⟨q, rfl⟩ := coord.surjective v
    have hSame : K.Adj (e (flip p)).val.val (e q).val.val ↔ K.Adj (e p).val.val (e q).val.val := by
      have hBit (a b : Bool) : (!a) ≠ b ↔ a = b := (not_congr Bool.not_eq_iff).trans not_not
      rw [he, he]
      simp only [flip, hBit, Bool.not_eq_iff, or_comm]
    simp only [mate, Equiv.symm_apply_apply]
    change (if K.Adj (e (flip p)).val.val (e q).val.val then (1 : ZMod 2) else 0) = _
    simp only [hSame]
    rfl

section Relabelling

variable (G : SimpleGraph V) (x : V) (hG : G.IsSRGWith 99 14 1 2) (q : FanOrder)

private abbrev fanRelabelling := fanIsomorphisms G K x z hG hK q

private abbrev outerRelabelling : Outer G x ≃ Outer K z :=
  relabelOuter G K x z hG hK (fanRelabelling K z hK G x hG q)

private abbrev normalized : Completion K z :=
  normalize G K x z hG hK (fanRelabelling K z hK G x hG q)

private theorem adjacency_normalized (u v : Outer G x) :
    (normalized K z hK G x hG q).val.Adj (outerRelabelling K z hK G x hG q u).val
      (outerRelabelling K z hK G x hG q v).val ↔ G.Adj u.val v.val :=
  normalize_adj_relabelOuter G K x z hG hK (fanRelabelling K z hK G x hG q) u v

private theorem labelGroups_normalized (u : Outer G x) :
    labelGroups K z hK (outerRelabelling K z hK G x hG q u) =
      (labelGroups G x hG u).map q.1.toEmbedding := by
  simp only [labelGroups, outerRelabelling, relabelOuter_labels, Finset.map_eq_image,
    Finset.image_image]
  apply Finset.image_congr
  intro a _
  exact fanIsomorphisms_group G K x z hG hK q a

private theorem vertex_at_location {v : V} {I : SquareIndex} (hv : location K z hK v = some I) :
    ∃ a : Outer G x, (outerRelabelling K z hK G x hG q a).val = v ∧
      (labelGroups G x hG a).map q.1.toEmbedding = I.val := by
  obtain ⟨hExt, hi⟩ := (location_eq_some K z hK).mp hv
  obtain ⟨a, ha⟩ := (outerRelabelling K z hK G x hG q).surjective ⟨v, hExt⟩
  exact ⟨a, congrArg Subtype.val ha,
    (labelGroups_normalized K z hK G x hG q a).symm.trans (by rw [ha]; exact hi)⟩

private theorem fixed_adjacency_normalized (hKM : FollowsFanPairs K z hK) (hGM : FollowsFanPairs G x hG)
    (u v : V) (hn : ¬ ∃ I J, location K z hK u = some I ∧ location K z hK v = some J ∧
      Disjoint I.val J.val) :
    (normalized K z hK G x hG q).val.Adj u v ↔ K.Adj u v := by
  let f := outerRelabelling K z hK G x hG q
  by_cases hExt : u ∈ exterior K z ∧ v ∈ exterior K z
  · obtain ⟨a, ha⟩ := f.surjective ⟨u, hExt.1⟩
    obtain ⟨b, hb⟩ := f.surjective ⟨v, hExt.2⟩
    have hua : (f a).val = u := congrArg Subtype.val ha
    have hvb : (f b).val = v := congrArg Subtype.val hb
    rw [← hua, ← hvb] at hn ⊢
    have hKDis : ¬Disjoint (labelGroups K z hK (f a)) (labelGroups K z hK (f b)) :=
      fun hd => hn ⟨outerIndex K z hK (f a), outerIndex K z hK (f b),
        location_outer K z hK _, location_outer K z hK _, hd⟩
    have hA := labelGroups_normalized K z hK G x hG q a
    have hB := labelGroups_normalized K z hK G x hG q b
    rw [adjacency_normalized K z hK G x hG q]
    by_cases hEq : labelGroups G x hG a = labelGroups G x hG b
    · have hEqK : labelGroups K z hK (f a) = labelGroups K z hK (f b) := by rw [hA, hB, hEq]
      rw [adj_iff_shared_label_of_same_groups G x hG hGM a b hEq,
        adj_iff_shared_label_of_same_groups K z hK hKM (f a) (f b) hEqK,
        relabelOuter_labels, relabelOuter_labels, Finset.disjoint_map]
      exact and_congr (not_congr (show f a = f b ↔ a = b from f.injective.eq_iff).symm) Iff.rfl
    · have hEqK : labelGroups K z hK (f a) ≠ labelGroups K z hK (f b) := by
        rw [hA, hB]
        exact (Finset.map_injective _).ne hEq
      have hDisG : ¬Disjoint (labelGroups G x hG a) (labelGroups G x hG b) := by
        rwa [hA, hB, Finset.disjoint_map] at hKDis
      exact iff_of_false
        (fun hg => (adj_eq_or_disjoint_groups G x hG hGM hg).elim hEq hDisG)
        (fun hk => (adj_eq_or_disjoint_groups K z hK hKM hk).elim hEqK hKDis)
  · apply ((normalized K z hK G x hG q).property.2 u v ?_).symm
    simp only [mem_exterior] at hExt
    tauto

private theorem edge_type_normalized (hGM : FollowsFanPairs G x hG)
    {u v : V} {I J : SquareIndex} (hu : location K z hK u = some I) (hv : location K z hK v = some J)
    (hAdj : (normalized K z hK G x hG q).val.Adj u v) :
    I = J ∨ Disjoint I.val J.val := by
  obtain ⟨a, rfl, hI⟩ := vertex_at_location K z hK G x hG q hu
  obtain ⟨b, rfl, hJ⟩ := vertex_at_location K z hK G x hG q hv
  rw [Subtype.ext_iff, ← hI, ← hJ, Finset.map_inj, Finset.disjoint_map]
  exact adj_eq_or_disjoint_groups G x hG hGM ((adjacency_normalized K z hK G x hG q a b).mp hAdj)

private theorem matching_normalized (hGM : FollowsFanPairs G x hG) {I J : SquareIndex}
    (hd : Disjoint I.val J.val) (u : ↥(verticesOfSquare (location K z hK) I)) :
    ∃! v : ↥(verticesOfSquare (location K z hK) J),
      (normalized K z hK G x hG q).val.Adj u.val v.val := by
  let f := outerRelabelling K z hK G x hG q
  let perm := q.1.finsetCongr
  let Jold := perm.symm J.val
  have hJmap : Jold.map q.1.toEmbedding = J.val := perm.apply_symm_apply _
  have hJcard : Jold.card = 2 := by
    rw [← Finset.card_map q.1.toEmbedding, hJmap]
    exact card_squareIndex_val J
  obtain ⟨a, hua, hA⟩ := vertex_at_location K z hK G x hG q ((mem_verticesOfSquare ..).mp u.property)
  have hdOld : Disjoint (labelGroups G x hG a) Jold := by
    rw [← Finset.disjoint_map q.1.toEmbedding, hA, hJmap]
    exact hd
  let blockMap : ↥(block G x hG Jold) ≃ ↥(block K z hK J.val) :=
    Equiv.subtypeEquiv f (fun b => by
      change b ∈ block G x hG Jold ↔ f b ∈ block K z hK J.val
      rw [mem_block, mem_block, show labelGroups K z hK (f b) = _ from
        labelGroups_normalized K z hK G x hG q b]
      exact ⟨fun he => by rw [he]; exact hJmap, fun he => perm.injective (he.trans hJmap.symm)⟩)
  let squareMap := blockMap.trans (frameSquareEquiv K z hK J)
  obtain ⟨b, hb, hUnique⟩ := existsUnique_adj_in_block G x hG hGM hJcard a hdOld
  refine ⟨squareMap ⟨b, hb.1⟩, ?_, ?_⟩
  · rw [← hua]
    exact (adjacency_normalized K z hK G x hG q a b).mpr hb.2
  · intro v hv
    let c := squareMap.symm v
    have hcv : (f c.val).val = v.val := congrArg Subtype.val (squareMap.apply_symm_apply v)
    have hAdj := (adjacency_normalized K z hK G x hG q a c.val).mp (by rw [hua, hcv]; exact hv)
    apply squareMap.symm.injective
    rw [squareMap.symm_apply_apply]
    exact Subtype.ext (hUnique c.val ⟨c.property, hAdj⟩)

private theorem has_square_matchings_normalized (hKM : FollowsFanPairs K z hK)
    (hGM : FollowsFanPairs G x hG) :
    HasSquareMatchings (location K z hK) K (normalized K z hK G x hG q).val where
  srg := (normalized K z hK G x hG q).property.1
  fixed := fixed_adjacency_normalized K z hK G x hG q hKM hGM
  same_or_disjoint := edge_type_normalized K z hK G x hG q hGM
  matching := matching_normalized K z hK G x hG q hGM

end Relabelling

/-- The factor counts the orderings of one chosen admissible root per class. -/
theorem card_classesWithFanPairRoot_mul_le (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (ClassesWithFanPairRoot V) * (2 ^ 7 * Nat.factorial 7) ≤ 24 ^ 70 := by
  classical
  let C := ClassesWithFanPairRoot V
  change Nat.card C * (2 ^ 7 * Nat.factorial 7) ≤ 24 ^ 70
  cases isEmpty_or_nonempty C with
  | inl hEmpty =>
    rw [Nat.card_eq_zero.mpr (Or.inl hEmpty), zero_mul]
    exact Nat.zero_le _
  | inr hSome =>
    obtain ⟨c₀⟩ := hSome
    have hWitness (c : C) : ∃ (G : AsymmetricSRG V) (x : V),
        Quotient.mk (isoSetoid V) G = c.val ∧ FollowsFanPairs G.val x G.property.1 := c.property
    choose rep root hClass hMatch using hWitness
    let K := (rep c₀).val
    let z := root c₀
    let hK := (rep c₀).property.1
    let P (L : Completion K z) := HasSquareMatchings (location K z hK) K L.val
    have hRep : Function.Injective (fun c => Quotient.mk (isoSetoid V) (rep c)) := by
      intro c d he
      exact Subtype.ext ((hClass c).symm.trans (he.trans (hClass d)))
    have hNorm : Nat.card C * (2 ^ 7 * Nat.factorial 7) ≤ Nat.card {L : Completion K z // P L} :=
      card_selected_with_one_root_mul_fanOrder_le K z hK rep hRep root P
        (fun c q => has_square_matchings_normalized K z hK _ _ _ q (hMatch c₀) (hMatch c))
    let forget (L : {L : Completion K z // P L}) :
        {G : SimpleGraph V // HasSquareMatchings (location K z hK) K G} :=
      ⟨L.val.val, L.property⟩
    have hForget : Function.Injective forget := by
      intro p q he
      have hGraph := congrArg
        (fun L : {G : SimpleGraph V // HasSquareMatchings (location K z hK) K G} => L.val) he
      exact Subtype.ext (Subtype.ext hGraph)
    exact hNorm.trans ((Nat.card_le_card_of_injective forget hForget).trans
      (card_completions_of_squareFrame_le (card_frameSquare K z hK) (square_zero K z hK (hMatch c₀))))

theorem card_classesWithFanPairRoot_le (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (ClassesWithFanPairRoot V) ≤ 24 ^ 70 / (2 ^ 7 * Nat.factorial 7) := by
  exact (Nat.le_div_iff_mul_le (by norm_num [Nat.factorial])).mpr (card_classesWithFanPairRoot_mul_le V)

theorem card_classesWithFanPairRoot_lt_639_mul_pow88 (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (ClassesWithFanPairRoot V) < 639 * 10 ^ 88 :=
  card_lt_of_normalized_matching_bound _ (card_classesWithFanPairRoot_mul_le V)

/-- The family counted by the fan-pair-root bound is empty. -/
theorem card_classesWithFanPairRoot_eq_zero (V : Type*) [Fintype V] [DecidableEq V] :
    Nat.card (ClassesWithFanPairRoot V) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro c
  obtain ⟨G, z, _, hM⟩ := c.property
  exact FloodAsymmetryFiberTriangles.not_followsFanPairs G.val z G.property.1 hM

end

end FloodAsymmetryFiberClassCount
