/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodF1Base.lean — kernel-verified finite cores of Round 34 (the
   f = 1 class system, thm:f1class + cor:speccap); mathlib-free,
   Boolean/arithmetic checks closed by rfl.

   §1 the f = 1 w-table row law: sum_p (4 - 2[p in e]) = 24 for every
      class edge e of K7 (the "means 24" of the class system).
   §2 the coarse stratification: the two ledger equations
      2*own + sharing = 4 and own + sharing + disjoint = 12 pin every
      profile to (alpha, 4 - 2 alpha, 8 + alpha), alpha in {0,1,2};
      self-matched blocks (own >= 2) are forced to alpha = 2.
   §3 THE SPECTRAL CAP (cor:speccap): the 21x21 moment matrix
      BASE = 32 I + 12 A1 + 16 A2 over the Johnson scheme J(7,2)
      (s = 2 diag / s = 1 / s = 0) satisfies
        (BASE - 312 I)(BASE - 4 I)(BASE - 24 I) = 0,
      has row sums 312 (the 1-eigenvector), trace 672 and square-trace
      105504 — which force the eigenvalue multiplicities (1, 6, 14):
      BASE = 312 P1 + 4 P6 + 24 P14 exactly. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 the w-table row law ---------- -/
def k7edges : List (Nat × Nat) :=
  (range 7).flatMap fun i => ((range 7).filter (fun j => i < j)).map fun j => (i, j)

theorem k7_count : k7edges.length = 21 := by rfl

def inE (p : Nat) (e : Nat × Nat) : Bool := p == e.1 || p == e.2

def wrow (e : Nat × Nat) : Nat :=
  ((range 7).map fun p => 4 - 2 * (if inE p e then 1 else 0)).foldl (· + ·) 0

def wrowCheck : Bool := k7edges.all fun e => wrow e == 24

theorem f1_wtable_rows : wrowCheck = true := by rfl

/- ---------- §2 the coarse stratification ---------- -/
def strataCheck : Bool :=
  (range 13).all fun own => (range 13).all fun sh => (range 13).all fun dis =>
    !(2 * own + sh == 4 && own + sh + dis == 12) ||
      (own ≤ 2 && sh == 4 - 2 * own && dis == 8 + own)

theorem f1_strata_pinned : strataCheck = true := by rfl

/-- self-matched blocks carry own >= 2, so alpha = 2 exactly. -/
def selfMatchedCheck : Bool :=
  (range 13).all fun own => (range 13).all fun sh => (range 13).all fun dis =>
    !(2 * own + sh == 4 && own + sh + dis == 12 && 2 ≤ own) ||
      (own == 2 && sh == 0 && dis == 10)

theorem f1_selfmatched_alpha2 : selfMatchedCheck = true := by rfl

/- ---------- §3 the spectral cap BASE ---------- -/
/- BASE entries by edge intersection s: 32 on the diagonal (s = 2),
   12 for s = 1, 16 for s = 0 — the (4 - s)(n^2 - n delta) + 14 n delta
   table at n = 2. -/
def sInt (e f : Nat × Nat) : Nat :=
  (if inE e.1 f then 1 else 0) + (if inE e.2 f then 1 else 0)

def baseEnt (e f : Nat × Nat) : Int :=
  if e == f then 32 else if sInt e f == 1 then 12 else 16

/-- the constant table is exactly the moment formula
    (4 - s)(n_l n_k - delta n_l) + 14 delta n_l at n = 2. -/
def baseFormulaCheck : Bool :=
  (range 3).all fun s =>
    (if s == 2 then ((4 - (s : Int)) * (2 * 2 - 2) + 14 * 2 == 32)
     else ((4 - (s : Int)) * (2 * 2) == if s == 1 then 12 else 16))

theorem base_is_moment_table : baseFormulaCheck = true := by rfl

def bmat : List (List Int) :=
  k7edges.map fun e => k7edges.map fun f => baseEnt e f

def ident (c : Int) : List (List Int) :=
  (range 21).map fun i => (range 21).map fun j => if i == j then c else 0

def msub (A B : List (List Int)) : List (List Int) :=
  (List.zip A B).map fun (ra, rb) => (List.zip ra rb).map fun (x, y) => x - y

def mmul (A B : List (List Int)) : List (List Int) :=
  A.map fun ra =>
    (range 21).map fun j =>
      ((List.zip ra (B.map fun rb => rb.getD j 0)).map fun (x, y) => x * y).foldl (· + ·) 0

def M1 : List (List Int) := msub bmat (ident 312)
def M2 : List (List Int) := msub bmat (ident 4)
def M3 : List (List Int) := msub bmat (ident 24)

def M12 : List (List Int) := mmul M1 M2
def M123 : List (List Int) := mmul M12 M3

/-- the annihilating polynomial: (BASE-312I)(BASE-4I)(BASE-24I) = 0. -/
def annihilCheck : Bool := M123.all fun row => row.all fun x => x == 0

theorem base_annihilated : annihilCheck = true := by rfl

/-- row sums 312: the all-ones vector lies in the 312-eigenspace. -/
def rowSumCheck : Bool :=
  bmat.all fun row => row.foldl (· + ·) 0 == 312

theorem base_row_sums : rowSumCheck = true := by rfl

/-- trace 672 and square-trace 105504. -/
def trOf (A : List (List Int)) : Int :=
  ((range 21).map fun i => (A.getD i []).getD i 0).foldl (· + ·) 0

def BB : List (List Int) := mmul bmat bmat

theorem base_traces : trOf bmat = 672 ∧ trOf BB = 105504 := by
  exact ⟨by rfl, by rfl⟩

/-- multiplicity forcing: with spectrum in {312, 4, 24}, the three
    moment equations m1 + m2 + m3 = 21, 312 m1 + 4 m2 + 24 m3 = 672,
    312^2 m1 + 16 m2 + 576 m3 = 105504 have the UNIQUE nonnegative
    solution (1, 6, 14): BASE = 312 P1 + 4 P6 + 24 P14. -/
def multCheck : Bool :=
  (range 22).all fun m1 => (range 22).all fun m2 => (range 22).all fun m3 =>
    !(m1 + m2 + m3 == 21 && 312 * m1 + 4 * m2 + 24 * m3 == 672 &&
      312 * 312 * m1 + 16 * m2 + 576 * m3 == 105504) ||
      (m1 == 1 && m2 == 6 && m3 == 14)

theorem base_multiplicities : multCheck = true := by rfl

/-- diagonal consistency: the eigen-decomposition returns the diagonal,
    312*1 + 4*6 + 24*14 = 672 = 21*32 — the projector weights account
    for every diagonal entry exactly. -/
theorem cap_diagonal : 312 * 1 + 4 * 6 + 24 * 14 = 672 ∧ 21 * 32 = 672 := by
  exact ⟨by rfl, by rfl⟩
