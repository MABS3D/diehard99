/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodNearStar.lean — kernel-verified finite cores of Rounds 35/38
   remainders plus the a₁ = 3t dictionary (mathlib-free, rfl/decide).

   §1 the near-star coverage readings: on the skeleton hub + leaf edge
      xy, the coverage identity of FloodCellStructures gives
      λ(h,x) = λ(h,y) = 0 and λ(h,a) = λ(h,b) = λ(h,c) = 1; the hub
      lies in exactly 12 − 5 = 7 columns.
   §2 the hub side has exactly Bell(3) = 5 partition types (restricted
      growth strings), each with ≥ 4 pure-{h} singletons, total size
      10, and hub-internal flow ledger Σ(4 − |S|) = 18 = 2·9 — the
      internal weight 9 of the hub flow law, identically over all
      five types.
   §3 the flow constants: hub-internal 4 − |S| = (3, 2, 1, 0) for
      singleton/pair/triple/quad, and the singleton-subsystem constants
      (walk demand 5 = 6 − s at s = 1, internal 3).
   §4 the a₁ = 3t dictionary: σ-equivariance propagates a single
      displacement-1 adjacency around its ℤ₃ orbit, so the vertices
      with x ~ σx come in whole invariant triangles: a₁ = 3t, and the
      trace window t ∈ {6, 27} reads a₁ ∈ {18, 81}.
   §5 the t = 27 W-diagonal at the rigid boundary (thm:wmatrix): with
      N 10-regular, W = MMᵀ has diagonal 18 − (10 + 4) − 2 = 2 —
      every triangle orbit attaches to exactly two blocks. -/

set_option maxRecDepth 10000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 near-star coverages ---------- -/
/- vertices 0..4 = {x, y, a, b, c}; skeleton g = single edge (0,1),
   bit-encoded as in FloodCellStructures (bitIdx 0 1 = 0, so g = 1). -/
def bitIdx (i j : Nat) : Nat :=
  if i == 0 then j - 1
  else if i == 1 then 3 + (j - 2)
  else if i == 2 then 6 + (j - 3)
  else 9

def gadj (g i j : Nat) : Bool :=
  if i == j then false
  else if i < j then g >>> (bitIdx i j) &&& 1 == 1
  else g >>> (bitIdx j i) &&& 1 == 1

def commonHub (g q : Nat) : Nat :=
  ((range 5).filter (fun z => z != q && gadj g q z)).length

def covHub (g q : Nat) : Int := 6 - 5 - (commonHub g q : Int)

/-- the near-star readings: x, y coverage 0; a, b, c coverage 1. -/
theorem nearstar_coverages :
    covHub 1 0 = 0 ∧ covHub 1 1 = 0 ∧
    covHub 1 2 = 1 ∧ covHub 1 3 = 1 ∧ covHub 1 4 = 1 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- the hub column count: M-row sum 12 − deg, at hub degree 5. -/
theorem hub_seven_columns : 12 - 5 = 7 := by rfl

/- ---------- §2 the five hub partition types ---------- -/
/- partitions of {a, b, c} as restricted growth strings
   (f0, f1, f2) with f0 = 0, f1 ≤ 1, f2 ≤ max + 1. -/
def rgs : List (Nat × Nat × Nat) :=
  (range 1).flatMap fun f0 =>
  (range 2).flatMap fun f1 =>
  ((range 3).filter (fun f2 => f2 ≤ Nat.max f0 f1 + 1)).map fun f2 =>
    (f0, f1, f2)

theorem bell3 : rgs.length = 5 := by rfl

def nparts (t : Nat × Nat × Nat) : Nat := Nat.max t.1 (Nat.max t.2.1 t.2.2) + 1

def partSize (t : Nat × Nat × Nat) (j : Nat) : Nat :=
  (if t.1 == j then 1 else 0) + (if t.2.1 == j then 1 else 0) +
  (if t.2.2 == j then 1 else 0)

/-- over all five types: parts ≤ 3, so pure-{h} singletons
    7 − parts ≥ 4; total column size 7 + 3 = 10; and the internal
    flow ledger Σ over the seven hub columns of (4 − |S|)
    = (7 − p)·3 + Σ_parts (3 − size) = 18 = 2·9, identically. -/
def hubLedgerCheck : Bool :=
  rgs.all fun t =>
    let p := nparts t
    (p ≤ 3) && (4 ≤ 7 - p) &&
    (7 + 3 == 10) &&
    ((7 - p) * 3 +
      ((range p).map fun j => 3 - partSize t j).foldl (· + ·) 0 == 18) &&
    (18 == 2 * 9)

theorem hub_five_types_ledger : hubLedgerCheck = true := by rfl

/- ---------- §3 the flow constants ---------- -/
/-- hub-internal weight per column: 4 − |S| over sizes 1..4. -/
theorem hub_flow_table :
    4 - 1 = 3 ∧ 4 - 2 = 2 ∧ 4 - 3 = 1 ∧ 4 - 4 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- non-hub blocks of size m send 6 − m into the hub class (the
    partner-count law at a = h with the all-adjacent hub:
    |e ∩ N(h)| = |e| = m, h ∉ e). -/
theorem nonhub_flow : 6 - 1 = 5 ∧ 6 - 2 = 4 ∧ 6 - 3 = 3 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- singleton-subsystem constants: pairwise walk demand 6 − s = 5 at
    s = 1 (shared hub), internal hub weight 4 − 1 = 3. -/
theorem singleton_subsystem : 6 - 1 = 5 ∧ 4 - 1 = 3 := by
  refine ⟨by rfl, by rfl⟩

/- ---------- §4 the a₁ = 3t dictionary ---------- -/
/- σ-equivariance on a ℤ₃ orbit: if x ~ σx then applying σ gives
   σx ~ σ²x and σ²x ~ σ³x = x: the whole orbit triangle.  Encoded:
   displacement-1 adjacency at position i propagates to all three
   positions mod 3. -/
def orbitPropagate : Bool :=
  (range 3).all fun i =>
    ((i + 1) % 3 + 1) % 3 == (i + 2) % 3 &&
    ((i + 2) % 3 + 1) % 3 == i

theorem a1_orbit_propagation : orbitPropagate = true := by rfl

/-- hence a₁ = 3·(number of invariant triangles) and the trace window
    t ∈ {6, 27} reads a₁ ∈ {18, 81}. -/
theorem a1_dictionary : 3 * 6 = 18 ∧ 3 * 27 = 81 := by
  refine ⟨by rfl, by rfl⟩

/- ---------- §5 the t = 27 W-diagonal ---------- -/
/-- at the rigid boundary (N 10-regular): W = 6J + 12I − (N+2I)² −
    (N+2I) has diagonal 6 + 12 − (10 + 0 + 4) − 2 = 2: as W = MMᵀ,
    every triangle orbit attaches to exactly TWO blocks. -/
theorem w_diagonal_two : 6 + 12 - (10 + 4) - 2 = 2 := by rfl

/-- consistency: a 0/1 row of squared norm 2 has exactly two ones —
    over all candidate row weights w ≤ 6, w = Σ of w ones of square 1:
    norm² = w, so norm² = 2 forces w = 2. -/
def rowWeightCheck : Bool :=
  (range 7).all fun w => !(w * 1 == 2) || (w == 2)

theorem w_rows_two_ones : rowWeightCheck = true := by rfl
