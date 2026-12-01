import Mathlib

/-
Diehard99 — Andrea Marchello. See CITATION.cff for attribution.
-/


/-!
# Pair counts for a response confined to two triangle fibres

The two profiles record the coefficients on three eight-cycles after
normalizing the six nonzero matching sums. Each far vertex contributes
one pair of values in each fibre. The tables below test the integer
marginals and common-neighbor counts of those pairs.
-/

namespace FloodAsymmetryFibreResponseCounts

open Finset

abbrev Value := Fin 7
abbrev Pair := Value × Value
abbrev PairedContacts := Pair × Pair

/-- Matching sums on the three eight-periods of the two fibres. -/
structure CycleProfile where
  firstSums : Fin 3 → Value
  secondSums : Fin 3 → Value

namespace CycleProfile

def aligned : CycleProfile := ⟨![1, 2, 3], ![1, 2, 3]⟩
def swapped : CycleProfile := ⟨![1, 2, 3], ![1, 3, 2]⟩

end CycleProfile

inductive Profile
  | aligned
  | swapped
  deriving DecidableEq

def Profile.cycles : Profile → CycleProfile
  | .aligned => CycleProfile.aligned
  | .swapped => CycleProfile.swapped

private def values : Profile → Finset Value
  | .aligned => {1, 2, 3, 4, 5, 6}
  | .swapped => {0, 2, 3, 4, 5}

private def pairs (p : Profile) : Finset Pair :=
  ((values p).product (values p)).filter fun uv => uv.1 ≤ uv.2

/-- A far vertex uses two unordered pairs with the same sum modulo seven. -/
def possibleContacts (p : Profile) : Finset PairedContacts :=
  ((pairs p).product (pairs p)).filter fun uv => uv.1.1 + uv.1.2 = uv.2.1 + uv.2.2

inductive CountEquation
  | first (p : Pair)
  | second (p : Pair)
  | common (a b : Value)
  deriving DecidableEq

private def hit {A : Type*} [DecidableEq A] (u v : A) : ℤ := if u = v then 1 else 0

private def multiplicity (a : Value) (p : Pair) : ℤ := hit a p.1 + hit a p.2

private def countCoeff : CountEquation → PairedContacts → ℤ
  | .first p, uv => hit p uv.1
  | .second p, uv => hit p uv.2
  | .common a b, uv => multiplicity a uv.1 * multiplicity b uv.2

private abbrev WingVertex := Fin 12

private def cyclePosition (u : WingVertex) : Fin 4 := ⟨u.val % 4, by omega⟩

private def inSameCycle (u : WingVertex) (i : Fin 4) : WingVertex :=
  ⟨4 * (u.val / 4) + i.val, by omega⟩

private def mate (u : WingVertex) : WingVertex :=
  inSameCycle u (![1, 0, 3, 2] (cyclePosition u))

private def across (u : WingVertex) : WingVertex :=
  inSameCycle u (![3, 0, 1, 2] (cyclePosition u))

/-- The second array uses the negative of the coefficients on its fibre,
so the sums at a far vertex must agree. -/
private def wingValues (p : CycleProfile) (u : WingVertex) : Value × Value :=
  let j : Fin 3 := ⟨u.val / 4, by omega⟩
  let x := p.firstSums j
  let y := p.secondSums j
  let a := 0 - 3 * x - y
  let b := y - 3 * x
  let c := 3 * b - a
  let d := b - 3 * a
  (![a, b, 0 - a, 0 - b] (cyclePosition u),
    ![0 - c, 0 - d, c, d] (cyclePosition u))

private def orderedPair (a b : Value) : Pair := if a ≤ b then (a, b) else (b, a)

private def pairQuota (w : WingVertex → Value) (p : Pair) : ℤ :=
  ∑ i : WingVertex, ∑ j : WingVertex,
    if i < j ∧ mate i ≠ j then hit p (orderedPair (w i) (w j)) else 0

private def valueCount (w : WingVertex → Value) (a : Value) : ℤ :=
  ∑ i : WingVertex, hit a (w i)

private def commonQuota (p : CycleProfile) (a b : Value) : ℤ :=
  let u := fun i => (wingValues p i).1
  let v := fun i => (wingValues p i).2
  2 * valueCount u a * valueCount v b - hit a b * valueCount u a -
    ∑ i : WingVertex, hit a (u i) *
      (hit b (v (across i)) + hit b (v (across (mate i))) + hit b (v (mate (across i))))

private def countQuota (p : CycleProfile) : CountEquation → ℤ
  | .first uv => pairQuota (fun i => (wingValues p i).1) uv
  | .second uv => pairQuota (fun i => (wingValues p i).2) uv
  | .common a b => commonQuota p a b

private def fitsContacts (p : CycleProfile) (contacts : Finset PairedContacts)
    (n : PairedContacts → ℤ) : Prop :=
  ∀ e, ∑ v ∈ contacts, countCoeff e v * n v = countQuota p e

/-- The integer pair quotas and common-neighbor counts of the profile. -/
def Fits (p : Profile) (n : PairedContacts → ℤ) : Prop :=
  fitsContacts p.cycles (possibleContacts p) n

abbrev Weights := List (CountEquation × ℤ)

def weightedCoeff (w : Weights) (v : PairedContacts) : ℤ :=
  (w.map fun e => e.2 * countCoeff e.1 v).sum

def weightedQuota (p : CycleProfile) (w : Weights) : ℤ :=
  (w.map fun e => e.2 * countQuota p e.1).sum

private theorem eval_weights (p : CycleProfile) (contacts : Finset PairedContacts)
    (n : PairedContacts → ℤ) (h : fitsContacts p contacts n)
    (w : Weights) :
    ∑ v ∈ contacts, weightedCoeff w v * n v = weightedQuota p w := by
  induction w with
  | nil => simp [weightedCoeff, weightedQuota]
  | cons e rest ih =>
    simpa only [weightedCoeff, weightedQuota, List.map_cons, List.sum_cons, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h e.1] using
      congrArg (e.2 * countQuota p e.1 + ·) ih

private theorem read_certificate (p : Profile) (n : PairedContacts → ℤ) (h : Fits p n)
    (w : Weights) (g : PairedContacts → ℤ) (c : ℤ)
    (hCoeff : ∀ v ∈ possibleContacts p, weightedCoeff w v = g v)
    (hQuota : weightedQuota p.cycles w = c) :
    ∑ v ∈ possibleContacts p, g v * n v = c := by
  rw [← hQuota, ← eval_weights p.cycles (possibleContacts p) n h w]
  exact Finset.sum_congr rfl fun v hv => congrArg (fun a => a * n v) (hCoeff v hv).symm

private theorem sum_hit (p : Profile) (n : PairedContacts → ℤ) (v : PairedContacts)
    (hv : v ∈ possibleContacts p) :
    ∑ u ∈ possibleContacts p, hit v u * n u = n v := by
  simp [hit, ite_mul, hv]

private def scalePair (s : Value) (p : Pair) : Pair := orderedPair (s * p.1) (s * p.2)

private def scaleContact (s : Value) (v : PairedContacts) : PairedContacts :=
  (scalePair s v.1, scalePair s v.2)

private def scaleEquation (s : Value) : CountEquation → CountEquation
  | .first p => .first (scalePair s p)
  | .second p => .second (scalePair s p)
  | .common a b => .common (s * a) (s * b)

private def scaleWeights (s : Value) (w : Weights) : Weights :=
  w.map fun e => (scaleEquation s e.1, e.2)

/-- Each row gives two values and their integer weight, grouped by counting equation. -/
private def quotaWeights (first second common : List (Value × Value × ℤ)) : Weights :=
  first.map (fun (a, b, w) => (.first (a, b), w)) ++
    second.map (fun (a, b, w) => (.second (a, b), w)) ++
    common.map (fun (a, b, w) => (.common a b, w))

private def firstAlignedWeights : Weights :=
  quotaWeights
    [(3, 4, 1), (3, 6, -4), (1, 3, 2), (4, 5, 8), (2, 5, 3), (1, 5, 2), (5, 5, -2),
     (4, 6, 1), (4, 4, -6), (2, 4, -4), (2, 6, 12), (1, 2, 5), (2, 2, -2), (1, 6, -2)]
    [(2, 6, -4), (2, 2, 6), (4, 4, -2), (1, 4, 2), (1, 5, 6), (3, 5, 16), (5, 6, -2),
     (5, 5, -15), (1, 3, -2), (3, 3, 4), (3, 6, -2)]
    [(1, 2, -4), (1, 3, 1), (2, 2, -1), (2, 3, 2), (2, 4, -2), (2, 5, 5), (2, 6, -3),
     (3, 3, -1), (3, 5, -3), (3, 6, 3), (4, 1, -4), (4, 2, 5), (4, 3, -2), (4, 4, 2),
     (4, 5, -3), (5, 2, 1), (5, 3, -4), (5, 4, 1), (5, 5, -8), (6, 1, 2), (6, 2, -4),
     (6, 3, 4), (6, 4, -3), (6, 5, 10)]

private def secondAlignedWeights : Weights :=
  quotaWeights
    [(3, 4, 2), (2, 3, -6), (3, 6, -6), (1, 3, 1), (4, 5, 10), (2, 5, -4), (5, 6, -5),
     (4, 4, -12), (2, 4, -4), (2, 6, 22), (2, 2, 5), (6, 6, 6)]
    [(2, 4, -2), (1, 2, -6), (2, 6, -8), (2, 2, 7), (3, 4, 1), (1, 4, -2), (4, 6, 6),
     (1, 5, 4), (3, 5, 50), (5, 6, -3), (1, 6, -2), (6, 6, 2)]
    [(1, 2, -4), (2, 1, 13), (2, 2, -3), (2, 3, 9), (2, 4, -5), (2, 6, -1), (3, 1, -1),
     (3, 4, 1), (3, 5, -1), (3, 6, 3), (4, 1, -1), (4, 2, 11), (4, 3, -7), (4, 4, 3),
     (4, 5, -12), (4, 6, -1), (5, 1, -4), (5, 2, 7), (5, 4, -1), (5, 6, -2), (6, 1, 4),
     (6, 2, -8), (6, 3, 5), (6, 4, -6), (6, 5, 12), (6, 6, -2)]

private def repeatValue (a : Value) : PairedContacts := ((a, a), (a, a))

private def mixedPair : PairedContacts := ((2, 6), (3, 5))
private def samePair : PairedContacts := ((3, 5), (3, 5))
private def otherPair : PairedContacts := ((2, 2), (1, 3))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem scaled_aligned_certificates : ∀ s : Value, s ≠ 0 →
    (∀ v : possibleContacts .aligned,
      weightedCoeff (scaleWeights s firstAlignedWeights) v.val =
        49 * (hit (scaleContact s mixedPair) v.val - hit (scaleContact s (repeatValue 5)) v.val)) ∧
    (∀ v : possibleContacts .aligned,
      weightedCoeff (scaleWeights s secondAlignedWeights) v.val =
        49 * (hit (scaleContact s samePair) v.val + 2 * hit (scaleContact s mixedPair) v.val +
          hit (scaleContact s otherPair) v.val)) ∧
    weightedQuota .aligned (scaleWeights s firstAlignedWeights) = 98 ∧
    weightedQuota .aligned (scaleWeights s secondAlignedWeights) = 245 := by
  decide

private theorem scaled_contacts_mem : ∀ s : Value, s ≠ 0 →
    scaleContact s mixedPair ∈ possibleContacts .aligned ∧
    scaleContact s (repeatValue 5) ∈ possibleContacts .aligned ∧
    scaleContact s samePair ∈ possibleContacts .aligned ∧
    scaleContact s otherPair ∈ possibleContacts .aligned := by decide

private theorem repeat_values_have_scale : ∀ a : Value, a ≠ 0 →
    ∃ s : Value, s ≠ 0 ∧ scaleContact s (repeatValue 5) = repeatValue a := by decide

/-- In the aligned profile, the two local counts force the repeated
pair to occur in at most one of the two fibres at a given far vertex. -/
private theorem aligned_repeat_zero (n : PairedContacts → ℤ)
    (h : Fits .aligned n) (hn : ∀ v ∈ possibleContacts .aligned, 0 ≤ n v) :
    ∀ a : Value, a ≠ 0 → n (repeatValue a) = 0 := by
  intro a ha
  obtain ⟨s, hs, hsa⟩ := repeat_values_have_scale a ha
  obtain ⟨h₁, h₂, h₃, h₄⟩ := scaled_aligned_certificates s hs
  obtain ⟨hm, hr, hd, ho⟩ := scaled_contacts_mem s hs
  have hFirst := read_certificate .aligned n h _
    (fun v => 49 * (hit (scaleContact s mixedPair) v - hit (scaleContact s (repeatValue 5)) v))
    _ (fun v hv => h₁ ⟨v, hv⟩) h₃
  have hSecond := read_certificate .aligned n h _
    (fun v => 49 * (hit (scaleContact s samePair) v + 2 * hit (scaleContact s mixedPair) v +
      hit (scaleContact s otherPair) v)) _ (fun v hv => h₂ ⟨v, hv⟩) h₄
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_hit .aligned n _ hm, sum_hit .aligned n _ hr] at hFirst
  simp only [mul_assoc, add_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_hit .aligned n _ hd, sum_hit .aligned n _ hm, sum_hit .aligned n _ ho] at hSecond
  have hPos := hn _ hr
  have hDiag := hn _ hd
  have hOther := hn _ ho
  rw [← hsa]
  omega

private def parityWeights : Weights :=
  (([1, 2, 3, 4, 5, 6] : List Value).flatMap fun s =>
    [(.first (scalePair s (4, 4)), 8), (.first (scalePair s (3, 5)), -2),
     (.second (scalePair s (4, 4)), 2), (.second (scalePair s (2, 6)), 6),
     (.common s s, 1), (.common s (2 * s), 5), (.common s (3 * s), -6),
     (.common s (4 * s), -5), (.common s (5 * s), -2), (.common s (6 * s), 2)]) ++
  [(.first (1, 6), -6), (.first (2, 5), -6), (.first (3, 4), -6)]

private def oppositePairCycle : Finset PairedContacts :=
  {((1, 6), (3, 4)), ((2, 5), (1, 6)), ((3, 4), (2, 5))}

private def parityCoeff (v : PairedContacts) : ℤ :=
  (if v = repeatValue v.1.1 then 1 else 0) - 2 * (if v ∈ oppositePairCycle then 1 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem parity_certificate :
    (∀ v : possibleContacts .aligned,
      weightedCoeff parityWeights v.val = 14 * parityCoeff v.val) ∧
    weightedQuota .aligned parityWeights = -126 := by
  decide

private theorem aligned_uses_nonzero_value :
    ∀ v : possibleContacts .aligned, v.val.1.1 ≠ 0 := by decide

private theorem no_aligned_counts (n : PairedContacts → ℤ) (h : Fits .aligned n)
    (hn : ∀ v ∈ possibleContacts .aligned, 0 ≤ n v) : False := by
  have hEven := read_certificate .aligned n h parityWeights (fun v => 14 * parityCoeff v)
    (-126) (fun v hv => parity_certificate.1 ⟨v, hv⟩) parity_certificate.2
  have hTerm (v : PairedContacts) (hv : v ∈ possibleContacts .aligned) :
      parityCoeff v * n v = -(2 * ((if v ∈ oppositePairCycle then 1 else 0) * n v)) := by
    by_cases he : v = repeatValue v.1.1
    · have hz := (congrArg n he).trans
        (aligned_repeat_zero n h hn _ (aligned_uses_nonzero_value ⟨v, hv⟩))
      simp [hz]
    · simp [parityCoeff, he]
  simp only [mul_assoc, ← Finset.mul_sum] at hEven
  have hSum :
      ∑ v ∈ possibleContacts .aligned, parityCoeff v * n v =
        -(2 * ∑ v ∈ possibleContacts .aligned, (if v ∈ oppositePairCycle then 1 else 0) * n v) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hTerm
  rw [hSum] at hEven
  omega

private def swapWeights : Weights :=
  quotaWeights
    [(0, 3, -2), (4, 5, 1), (2, 5, -2), (0, 5, -1), (0, 0, 6)]
    [(2, 3, 1), (2, 2, 4), (5, 5, 4), (0, 0, 6)]
    [(0, 0, 4), (0, 2, -2), (0, 3, -2), (0, 4, -1), (0, 5, -1), (2, 0, -1), (2, 2, -1),
     (2, 4, 1), (2, 5, 1), (4, 0, -3), (5, 0, -1), (5, 2, 3), (5, 3, 1), (5, 5, -1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem swap_certificate :
    (∀ v : possibleContacts .swapped, weightedCoeff swapWeights v.val = 28 * hit (repeatValue 0) v.val) ∧
    weightedQuota .swapped swapWeights = -28 := by
  decide

private theorem no_swapped_counts (n : PairedContacts → ℤ) (h : Fits .swapped n)
    (hn : ∀ v ∈ possibleContacts .swapped, 0 ≤ n v) : False := by
  have hEq := read_certificate .swapped n h swapWeights (fun v => 28 * hit (repeatValue 0) v)
    (-28) (fun v hv => swap_certificate.1 ⟨v, hv⟩) swap_certificate.2
  have hMem : repeatValue 0 ∈ possibleContacts .swapped := by decide
  simp only [mul_assoc, ← Finset.mul_sum, sum_hit .swapped n _ hMem] at hEq
  exact (by omega : ¬ 0 ≤ n (repeatValue 0)) (hn _ hMem)

/-- Both normalized profiles violate the exact integer counts. -/
theorem no_nonnegative_contact_counts (p : Profile) (n : PairedContacts → ℤ)
    (h : Fits p n) (hn : ∀ v ∈ possibleContacts p, 0 ≤ n v) : False := by
  cases p with
  | aligned => exact no_aligned_counts n h hn
  | swapped => exact no_swapped_counts n h hn

namespace CycleProfile

private def nonmatePairs (w : WingVertex → Value) : Finset Pair :=
  (((univ : Finset WingVertex).product univ).filter fun uv =>
    uv.1 < uv.2 ∧ mate uv.1 ≠ uv.2).image fun uv => orderedPair (w uv.1) (w uv.2)

/-- Pair allocations supported on nonmate pairs and equal sums. -/
def contacts (p : CycleProfile) : Finset PairedContacts :=
  ((nonmatePairs fun i => (wingValues p i).1).product
    (nonmatePairs fun i => (wingValues p i).2)).filter fun uv => uv.1.1 + uv.1.2 = uv.2.1 + uv.2.2

def fits (p : CycleProfile) (n : PairedContacts → ℤ) : Prop :=
  fitsContacts p p.contacts n

def valueMultiplicity (p : CycleProfile) (a : Value) : ℤ × ℤ :=
  (valueCount (fun i => (wingValues p i).1) a, valueCount (fun i => (wingValues p i).2) a)

/-- A coefficient and the coefficient of its mate minus three times it. -/
def mateTags (p : CycleProfile) (second : Bool) (u : Fin 12) : Value × Value :=
  let w := fun v => if second then (wingValues p v).2 else (wingValues p v).1
  (w u, w (mate u) - 3 * w u)

private theorem no_counts_of_negative_quota_on (p : CycleProfile) (D : Finset PairedContacts)
    (n : PairedContacts → ℤ) (h : fitsContacts p D n) (hn : ∀ v ∈ D, 0 ≤ n v)
    (w : Weights) (hCoeff : ∀ v : ↥D, 0 ≤ weightedCoeff w v.val)
    (hQuota : weightedQuota p w < 0) : False := by
  have hSum : 0 ≤ ∑ v ∈ D, weightedCoeff w v * n v :=
    Finset.sum_nonneg fun v hv => mul_nonneg (hCoeff ⟨v, hv⟩) (hn v hv)
  have hWeighted : 0 ≤ weightedQuota p w := hSum.trans_eq (eval_weights p D n h w)
  exact (not_lt_of_ge hWeighted) hQuota

/-- A signed combination of the counting equations with nonnegative
coefficients and negative total proves infeasibility over the integers. -/
theorem no_counts_of_negative_quota (p : CycleProfile) (n : PairedContacts → ℤ)
    (h : p.fits n) (hn : ∀ v ∈ p.contacts, 0 ≤ n v) (w : Weights)
    (hCoeff : ∀ v : p.contacts, 0 ≤ weightedCoeff w v.val)
    (hQuota : weightedQuota p w < 0) : False :=
  no_counts_of_negative_quota_on p p.contacts n h hn w hCoeff hQuota

private theorem contacts_eq_profile (p : Profile) :
    p.cycles.contacts = possibleContacts p := by
  cases p <;> decide

theorem no_aligned_or_swapped_counts (p : Profile) (n : PairedContacts → ℤ)
    (h : p.cycles.fits n) (hn : ∀ v ∈ p.cycles.contacts, 0 ≤ n v) : False := by
  simp only [fits, contacts_eq_profile] at h hn
  exact no_nonnegative_contact_counts p n h hn

end CycleProfile

end FloodAsymmetryFibreResponseCounts

#print axioms FloodAsymmetryFibreResponseCounts.no_nonnegative_contact_counts

/-!
## Restrictions on all normalized two-fibre profiles

The finite table records pairs of matching-sum triples, up to cycle
reordering, independent sign choices, and common unit scaling. The
combinatorial reduction to these triples is proved in asymmetry/PISTE.md.
The signed combinations below certify the integer quota exclusions.
-/

namespace FloodAsymmetryFibreProfileRestriction

open FloodAsymmetryFibreResponseCounts

def normalizedProfile : Fin 19 → CycleProfile :=
  ![⟨![0, 0, 1], ![0, 0, 1]⟩,
    ⟨![0, 0, 1], ![0, 1, 0]⟩,
    ⟨![0, 1, 1], ![0, 1, 1]⟩,
    ⟨![0, 1, 1], ![1, 0, 1]⟩,
    ⟨![0, 1, 2], ![0, 1, 2]⟩,
    ⟨![0, 1, 2], ![0, 2, 1]⟩,
    ⟨![0, 1, 2], ![1, 0, 2]⟩,
    ⟨![0, 1, 2], ![1, 2, 0]⟩,
    ⟨![0, 1, 2], ![2, 0, 1]⟩,
    ⟨![0, 1, 2], ![2, 1, 0]⟩,
    ⟨![1, 1, 1], ![1, 1, 1]⟩,
    ⟨![1, 1, 2], ![1, 1, 2]⟩,
    ⟨![1, 1, 2], ![1, 2, 1]⟩,
    ⟨![1, 1, 3], ![1, 1, 3]⟩,
    ⟨![1, 1, 3], ![1, 3, 1]⟩,
    CycleProfile.aligned,
    CycleProfile.swapped,
    ⟨![1, 2, 3], ![2, 3, 1]⟩,
    ⟨![1, 2, 3], ![3, 1, 2]⟩]

/-- The only normalized profile passing these counting conditions. -/
abbrev exceptionalProfile : CycleProfile := normalizedProfile 14

private def certificate : Fin 19 → Weights
  | 0 => quotaWeights [(0, 4, -1)] [] [(4, 4, 1)]
  | 1 => quotaWeights
      [(0, 0, 2), (0, 6, -2), (0, 1, -2)]
      [(0, 0, 2)]
      [(0, 0, 2), (0, 1, -1), (0, 3, -1), (1, 1, 1), (3, 3, -1), (4, 0, -1), (4, 3, 2),
       (4, 4, -1), (6, 0, -1), (6, 6, 1)]
  | 2 => quotaWeights
      [(0, 0, 8), (3, 3, 2), (2, 5, -2)]
      [(0, 0, 8), (2, 5, -2), (4, 4, 2)]
      [(0, 0, 3), (0, 3, -4), (0, 5, -3), (2, 0, -3), (2, 4, 3), (3, 2, -1), (3, 3, 1),
       (3, 5, 3), (4, 0, -4), (4, 4, 1), (5, 2, 4), (5, 4, -1)]
  | 3 => quotaWeights
      [(5, 6, 1), (2, 6, -2), (1, 3, -2), (1, 2, 2)]
      [(4, 6, -2), (5, 6, 2), (1, 2, 1), (1, 5, -2)]
      [(1, 1, 1), (1, 4, -1), (1, 5, 1), (2, 1, -1), (2, 5, 3), (2, 6, 1), (3, 1, 1),
       (3, 6, -1), (5, 2, 1), (6, 1, -1), (6, 4, 1), (6, 5, -1), (6, 6, 1)]
  | 4 => quotaWeights
      [(3, 6, 1), (1, 4, 1)]
      [(0, 2, -1), (0, 5, -1), (2, 3, -1), (4, 5, -1)]
      [(2, 2, 1), (2, 5, 1), (5, 2, 1), (5, 5, 1)]
  | 5 => quotaWeights [(0, 5, -1)] [] [(5, 5, 1)]
  | 6 => quotaWeights
      [(1, 3, -1)]
      [(3, 4, 1)]
      [(3, 3, 1), (3, 4, -2), (6, 3, -1)]
  | 9 => quotaWeights
      [(1, 5, -1), (1, 3, 2), (1, 6, 1)]
      [(1, 6, 1), (2, 6, -1), (4, 6, 2)]
      [(1, 1, 1), (1, 2, -1), (1, 4, 2), (1, 6, -4), (3, 1, -3), (3, 4, 3), (3, 6, 2),
       (4, 3, 1), (5, 6, -1), (6, 4, -3), (6, 6, 1)]
  | 10 => quotaWeights
      [(2, 3, -1)]
      [(2, 5, 1)]
      [(2, 2, 1), (2, 5, -2), (4, 2, -1)]
  | 11 => quotaWeights
      [(2, 3, -1), (4, 5, -1), (2, 5, -4), (4, 6, -6), (1, 4, 3), (1, 6, 7)]
      [(2, 5, -2), (2, 3, -1), (4, 5, -1), (3, 4, 2), (1, 3, -6), (3, 6, 3), (1, 6, 9)]
      [(1, 1, 6), (1, 4, -6), (1, 6, 6), (2, 1, 1), (2, 3, 2), (3, 6, -6), (4, 1, -3),
       (4, 3, -2), (4, 5, 2), (5, 1, -6), (5, 2, 6), (6, 1, 15), (6, 2, -6), (6, 3, -3),
       (6, 5, 1), (6, 6, 6)]
  | 12 => quotaWeights
      [(2, 3, -7474), (1, 3, 3190), (0, 3, -5530), (4, 5, -3718), (2, 5, -5056),
       (0, 5, 952), (4, 6, 3178), (0, 4, -1726), (1, 2, -3840), (0, 2, 904),
       (1, 6, 4544), (0, 6, -2468), (0, 1, -2492), (0, 0, 1224)]
      [(2, 5, -704), (2, 3, -3666), (0, 2, 796), (4, 5, -7422), (3, 4, 4560),
       (0, 4, -5634), (4, 6, 3242), (0, 5, 748), (5, 6, -3840), (0, 3, -1830),
       (1, 3, 3230), (0, 0, 5056), (0, 1, -2728), (0, 6, -2752), (1, 6, 8896)]
      [(0, 0, -1570), (0, 1, 2598), (0, 2, -130), (0, 5, -130), (0, 6, 2622),
       (1, 0, 2752), (1, 1, 3840), (1, 3, 4533), (1, 4, -308), (1, 5, -1911),
       (2, 3, -1615), (2, 4, 2817), (2, 5, 3831), (2, 6, -1911), (3, 1, 4657),
       (3, 2, -1595), (3, 3, 14350), (3, 5, 2895), (3, 6, -334), (4, 1, -2242),
       (4, 2, 993), (4, 3, -1860), (4, 4, 14350), (4, 5, -1589), (4, 6, 4663),
       (5, 1, -1929), (5, 2, 1929), (5, 3, 915), (5, 4, -1621), (6, 0, 2728),
       (6, 2, -1929), (6, 3, -2216), (6, 4, 4527), (6, 6, 3840)]
  | 13 => quotaWeights
      [(1, 3, -2), (3, 6, 3), (1, 4, 2)]
      [(2, 3, -2), (4, 5, -2), (4, 6, -2), (1, 4, 1)]
      [(1, 3, 1), (1, 4, -1), (1, 6, 3), (3, 2, 1), (3, 3, 1), (3, 4, -1), (3, 6, -1),
       (4, 2, -1), (4, 4, 1), (4, 6, 1), (5, 3, -1), (5, 4, 1), (6, 1, 1)]
  | _ => []

private abbrev differentMultiplicities (i : Fin 19) : Prop :=
  ∃ a : Value, let m := (normalizedProfile i).valueMultiplicity a; m.1 ≠ m.2

private abbrev negativeQuota (i : Fin 19) : Prop :=
  (∀ v : (normalizedProfile i).contacts, 0 ≤ weightedCoeff (certificate i) v.val) ∧
    weightedQuota (normalizedProfile i) (certificate i) < 0

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
private theorem checked_profiles (i : Fin 19) :
    i ≠ 14 → i = 15 ∨ i = 16 ∨ differentMultiplicities i ∨ negativeQuota i := by
  fin_cases i <;> decide

set_option maxHeartbeats 1700000 in
/-- Among the normalized profiles, the exact counts leave only the
profile whose matching sums are (1,1,3) and (1,3,1). -/
theorem only_exceptional_profile (i : Fin 19) (n : PairedContacts → ℤ)
    (hCounts : (normalizedProfile i).fits n)
    (hNonneg : ∀ v ∈ (normalizedProfile i).contacts, 0 ≤ n v)
    (hSame : ∀ a : Value, let m := (normalizedProfile i).valueMultiplicity a; m.1 = m.2) :
    i = 14 := by
  by_contra hi
  rcases checked_profiles i hi with rfl | rfl | ⟨a, ha⟩ | ⟨hc, hq⟩
  · exact CycleProfile.no_aligned_or_swapped_counts .aligned n hCounts hNonneg
  · exact CycleProfile.no_aligned_or_swapped_counts .swapped n hCounts hNonneg
  · exact ha (hSame a)
  · exact (normalizedProfile i).no_counts_of_negative_quota n hCounts hNonneg _ hc hq

end FloodAsymmetryFibreProfileRestriction

#print axioms FloodAsymmetryFibreProfileRestriction.only_exceptional_profile

/-!
## Parity for a shared profile on three triangle wings

If two currents agree on their common wing, the mate tags force the
same labelled pattern on all three wings. Each far vertex uses two
contacts in the closed twelve-vertex subset. Equal sums on the
three wing pairs then contradict the parity of the mixed pairs.
-/

namespace FloodAsymmetryFibreJointCounts

open Finset FloodAsymmetryFibreResponseCounts FloodAsymmetryFibreProfileRestriction

abbrev TagIndex := Fin 12

def tags : TagIndex → Value × Value :=
  ![(0, 1), (0, 6), (1, 0), (1, 4), (2, 5), (3, 3), (3, 6), (4, 1),
    (4, 4), (5, 2), (6, 0), (6, 3)]

def mateTag : TagIndex → TagIndex := ![3, 11, 6, 0, 8, 9, 2, 10, 4, 5, 7, 1]

def acrossTag : TagIndex → TagIndex := ![2, 10, 0, 7, 9, 5, 11, 3, 8, 4, 1, 6]

def closedTags : Finset TagIndex := {4, 5, 8, 9}

theorem exceptional_tag_sets :
    (∀ second : Bool, (univ.image (exceptionalProfile.mateTags second)) = univ.image tags) ∧
      (∀ u v : TagIndex, tags u = tags v → u = v) := by decide

theorem tag_transformations (i : TagIndex) :
    tags (mateTag i) = ((tags i).2 + 3 * (tags i).1, (tags i).1 - 3 * ((tags i).2 + 3 * (tags i).1)) ∧
      tags (acrossTag i) = ((tags i).2, (tags i).1) := by
  fin_cases i <;> decide

theorem closedTags_closed :
    ∀ i ∈ closedTags, mateTag i ∈ closedTags ∧ acrossTag i ∈ closedTags := by decide

def allowedPairs : Finset (TagIndex × TagIndex) :=
  ((univ : Finset TagIndex).product univ).filter fun p => p.1 < p.2 ∧ mateTag p.1 ≠ p.2

abbrev TagPair := ↥allowedPairs

def pairValue (p : TagPair) : Value :=
  (tags p.val.1).1 + (tags p.val.2).1

def closedHits (p : TagPair) : ℕ :=
  (if p.val.1 ∈ closedTags then 1 else 0) + (if p.val.2 ∈ closedTags then 1 else 0)

private def pairSignal (p : TagPair) : ZMod 2 :=
  if pairValue p = 2 then (closedHits p : ZMod 2) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem pair_signal_sum : (∑ p : TagPair, pairSignal p) = 1 := by decide

/-- The pair quotas and the two contacts in the closed subset rule out
simultaneous equal sums in the three triangle wings. -/
theorem no_joint_pair_allocation {X : Type*} [Fintype X]
    (pairs : Fin 3 → X ≃ TagPair)
    (hEqual : ∀ x i, pairValue (pairs i x) = pairValue (pairs 0 x))
    (hClosed : ∀ x, (∑ i, closedHits (pairs i x)) = 2) : False := by
  have hLocal (x : X) : ∑ i, pairSignal (pairs i x) = 0 := by
    by_cases hs : pairValue (pairs 0 x) = 2
    · simp only [pairSignal, hEqual x, hs, if_true, ← Nat.cast_sum, hClosed]
      decide
    · simp [pairSignal, hEqual x, hs]
  have hWing (i : Fin 3) : (∑ x, pairSignal (pairs i x)) = 1 :=
    (Equiv.sum_comp (pairs i) pairSignal).trans pair_signal_sum
  have hSwap := Finset.sum_comm (s := univ) (t := univ)
    (f := fun (i : Fin 3) (x : X) => pairSignal (pairs i x))
  simp only [hWing, hLocal, Finset.sum_const_zero] at hSwap
  exact (by decide : (∑ _ : Fin 3, (1 : ZMod 2)) ≠ 0) hSwap

end FloodAsymmetryFibreJointCounts

#print axioms FloodAsymmetryFibreJointCounts.no_joint_pair_allocation
