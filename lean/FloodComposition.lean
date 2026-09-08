/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodComposition.lean — kernel-verified finite cores of the
   COMPOSITION ARGUMENT (agent-reports/composition.md, closing GAP-L3):
   |Aut| ≤ 2 from the prime data.  Mathlib-free; Boolean exhaustives
   closed by rfl.  The abstract-group layer (Cauchy assembly, the
   center argument of Theorem 5.5) lives in the mathlib file
   Flood/Composition.lean.

   The single arithmetic fact doing all the work: 98 ≡ 2 (mod 4)
   (equivalently 99 ≡ 3).

   §1 the mod-4 ledger and the order-4 window: an order-4 element
      forces an involution with f(σ²) ≡ 3 (mod 4); with f ≤ 17 odd the
      window is exactly {3, 7, 11, 15} with n₄ ∈ {24, 23, 22, 21}.
   §2 the V₄ dichotomy: Burnside integrality Σfᵢ ≡ 1 (mod 4) holds iff
      an ODD number of the three (odd) fᵢ are ≡ 3 (mod 4) — so killing
      f ≡ 3 (mod 4) involutions kills V₄; verified over all odd
      triples ≤ 17.  The (H3⁻) minimality: all-fᵢ ≡ 1 forces
      Σfᵢ ≡ 3 ≠ 1.
   §3 the center-argument counting (Theorem 5.5 core): a 2-group
      fixing one vertex and acting freely elsewhere has order dividing
      98 = 2·7², so order ≤ 2; sharpness 98 = 2·49 (the campaign's
      m = 49 survives).
   §4 the 4-orbit pattern classification (Lemma 4.4.1): the rotation-
      invariant graphs on a 4-orbit are exactly 4K₁, C₄, 2K₂, K₄
      (all 64 graphs swept), and K₄ dies on λ = 1 (adjacent pair with
      two common neighbours). -/

set_option maxRecDepth 10000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 mod-4 ledger and the order-4 window ---------- -/
theorem mod4_ledger : 99 % 4 = 3 ∧ 98 % 4 = 2 ∧ 102 % 4 = 2 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- orbit arithmetic: 99 = f(τ) + 4n₄ forces f(τ) ≡ 3 (mod 4), for
    every admissible n₄. -/
def orderFourForcingCheck : Bool :=
  (range 25).all fun n4 => (99 - 4 * n4) % 4 == 3

theorem order4_forces_f3mod4 : orderFourForcingCheck = true := by rfl

/-- the window: odd f ≤ 17 with f ≡ 3 (mod 4) is exactly
    {3, 7, 11, 15}, with n₄ = (99−f)/4 ∈ {24, 23, 22, 21}. -/
def windowCheck : Bool :=
  ((range 18).filter (fun f => f % 2 == 1 && f % 4 == 3)) == [3, 7, 11, 15] &&
  ([3, 7, 11, 15].map fun f => (99 - f) / 4) == [24, 23, 22, 21] &&
  ([3, 7, 11, 15].all fun f => (99 - f) % 4 == 0)

theorem order4_window : windowCheck = true := by rfl

/-- the Burnside reading of the order-4 kill under the massacre:
    (99 + 2·1 + 1)/4 = 102/4 is not an integer. -/
theorem burnside_order4_massacre : 102 % 4 ≠ 0 := by decide

/- ---------- §2 the V₄ dichotomy ---------- -/
/-- over ALL triples of odd f₁, f₂, f₃ ≤ 17: Burnside integrality
    Σfᵢ ≡ 1 (mod 4) holds iff an odd number of the fᵢ are ≡ 3 (mod 4).
    Hence (H3⁻) — no involution with f ≡ 3 (mod 4) — kills V₄. -/
def odds : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17]

def v4DichotomyCheck : Bool :=
  odds.all fun f1 => odds.all fun f2 => odds.all fun f3 =>
    ((f1 + f2 + f3) % 4 == 1) ==
      (((if f1 % 4 == 3 then 1 else 0) + (if f2 % 4 == 3 then 1 else 0)
        + (if f3 % 4 == 3 then 1 else 0)) % 2 == 1)

theorem v4_dichotomy : v4DichotomyCheck = true := by rfl

/-- (H3⁻) minimality direction: if ALL three fᵢ ≡ 1 (mod 4), the
    Burnside congruence fails (Σ ≡ 3), over the whole box. -/
def ones : List Nat := [1, 5, 9, 13, 17]

def h3minusKillCheck : Bool :=
  ones.all fun f1 => ones.all fun f2 => ones.all fun f3 =>
    (f1 + f2 + f3) % 4 == 3

theorem h3minus_kills_v4 : h3minusKillCheck = true := by rfl

/-- massacre reading: f₁ = f₂ = f₃ = 1 needs 99 = 1 + 4n₄:
    4 ∤ 98. -/
theorem klein_regular_obstruction : 98 % 4 ≠ 0 := by decide

/- ---------- §3 the center-argument counting (Theorem 5.5) ---------- -/
/-- a 2-group of order 2^a acting with one global fixed vertex and
    freely on the other 98 points has 2^a ∣ 98; since 98 = 2·7²,
    a ≤ 1. -/
def centerCountCheck : Bool :=
  (range 8).all fun a => (98 % (2 ^ a) == 0) == (a ≤ 1)

theorem two_group_divides_98 : centerCountCheck = true := by rfl

/-- sharpness: a = 1 survives exactly — the campaign's f = 1
    involution with m = 49 free 2-orbits. -/
theorem sharpness_f1 : 98 = 2 * 49 := by rfl

/- ---------- §4 the 4-orbit pattern classification ---------- -/
/- graphs on {0,1,2,3} encoded by 6 bits over pairs (i<j) in lex
   order: 01, 02, 03, 12, 13, 23.  Rotation ρ = (0 1 2 3). -/
def pIdx (i j : Nat) : Nat :=
  if i == 0 then j - 1
  else if i == 1 then j + 1
  else 5

def hasEdge (g i j : Nat) : Bool :=
  if i == j then false
  else if i < j then g >>> (pIdx i j) &&& 1 == 1
  else g >>> (pIdx j i) &&& 1 == 1

def rotInvariant (g : Nat) : Bool :=
  (range 4).all fun i => (range 4).all fun j =>
    hasEdge g i j == hasEdge g ((i + 1) % 4) ((j + 1) % 4)

/-- the rotation-invariant graphs are exactly: empty (0), the diagonal
    matching 2K₂ (bits 02, 13 → 2 + 16 = 18), the 4-cycle C₄
    (bits 01, 12, 23, 03 → 1 + 8 + 32 + 4 = 45), and K₄ (63). -/
def patternCheck : Bool :=
  ((range 64).filter rotInvariant) == [0, 18, 45, 63]

theorem four_orbit_patterns : patternCheck = true := by rfl

/-- K₄ dies on λ = 1: the adjacent pair (0,1) of K₄ has two common
    neighbours (2 and 3) — exceeding the srg's exactly-one. -/
def k4CommonsCheck : Bool :=
  (((range 4).filter fun z =>
    z != 0 && z != 1 && hasEdge 63 0 z && hasEdge 63 1 z).length == 2) &&
  decide (2 > 1)

theorem k4_lambda_clash : k4CommonsCheck = true := by rfl

/-- and in the C₄ pattern (45): the diagonal pair (0,2) is non-adjacent
    with BOTH μ = 2 commons inside the orbit (1 and 3) — no external
    vertex may be adjacent to both diagonal ends (cor 4.4.3). -/
def c4DiagonalCheck : Bool :=
  (hasEdge 45 0 2 == false) &&
  (((range 4).filter fun z =>
    z != 0 && z != 2 && hasEdge 45 0 z && hasEdge 45 2 z).length == 2)

theorem c4_diagonal_saturated : c4DiagonalCheck = true := by rfl
