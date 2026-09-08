/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodClassKills.lean — kernel-verified finite cores of Rounds 30/32
   (mathlib-free; Prop `decide` where instances synthesize, otherwise
   Boolean exhaustive checks closed by `rfl` — the kernel evaluates the
   full search either way).

   S3 encoding: 0 = id, 1 = rho, 2 = rho^2, 3 = t01, 4 = t02, 5 = t12,
   acting on points {0,1,2}. parity: 0 for {0,1,2}, 1 for {3,4,5}. -/

def act (a p : Nat) : Nat :=
  match a, p with
  | 0, p => p
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 2
  | 4, 0 => 2 | 4, 1 => 1 | 4, 2 => 0
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1
  | _, p => p

def parity (a : Nat) : Nat := if a < 3 then 0 else 1

def range (n : Nat) : List Nat := List.range n

/-- discordant (Boolean): disagree at every point. -/
def discB (a b : Nat) : Bool := (range 3).all (fun p => act a p != act b p)

/-- discordant (Prop). -/
def disc (a b : Nat) : Prop := ∀ p, p < 3 → act a p ≠ act b p

instance (a b : Nat) : Decidable (disc a b) :=
  Nat.decidableBallLT 3 (fun p _ => act a p ≠ act b p)

/-- §1 discordance ⟺ distinct with equal parity (the A3-coset law). -/
theorem discord_iff_same_parity :
    ∀ a, a < 6 → ∀ b, b < 6 →
      (disc a b ↔ (a ≠ b ∧ parity a = parity b)) := by decide

/-- §1' pairwise-discordant triples lie in one A3-coset (kernel check). -/
def tripleCosetCheck : Bool :=
  (range 6).all fun a => (range 6).all fun b => (range 6).all fun c =>
    !(discB a b && discB b c && discB a c) ||
      (decide (parity a = parity b) && decide (parity b = parity c))

theorem discordant_triple_coset : tripleCosetCheck = true := by rfl

/-- §2 the alternating 4-cycle holonomy of two distinct transpositions
    is fixed-point-free: (t t')^2 fixes no point (kernel check). -/
def holonomyCheck : Bool :=
  ([3, 4, 5]).all fun t => ([3, 4, 5]).all fun t' =>
    (t == t') ||
      (range 3).all (fun p => act t (act t' (act t (act t' p))) != p)

theorem factorization_holonomy_fpf : holonomyCheck = true := by rfl

/-- §2' no beta-section over the odd coset: for every assignment of the
    three transpositions to the three one-factors of K4 (factor i gets
    transposition 3 + act c i for c < 6) and every vertex labeling, the
    six edge constraints cannot all hold.
    Factors: F0 = {01,23}, F1 = {02,13}, F2 = {03,12}. -/
def tau (c i : Nat) : Nat := 3 + act c i

def oddSectionCheck : Bool :=
  (range 6).all fun c =>
  (range 3).all fun l0 => (range 3).all fun l1 =>
  (range 3).all fun l2 => (range 3).all fun l3 =>
    !(act (tau c 0) l0 == l1 && act (tau c 0) l2 == l3 &&
      act (tau c 1) l0 == l2 && act (tau c 1) l1 == l3 &&
      act (tau c 2) l0 == l3 && act (tau c 2) l1 == l2)

theorem no_odd_section : oddSectionCheck = true := by rfl

/-- §3 the even-coset gradient kill: four cycles labeled by three
    rotation classes must repeat a class (kernel check). -/
def pigeonholeCheck : Bool :=
  (range 3).all fun f0 => (range 3).all fun f1 =>
  (range 3).all fun f2 => (range 3).all fun f3 =>
    (f0 == f1) || (f0 == f2) || (f0 == f3) ||
    (f1 == f2) || (f1 == f3) || (f2 == f3)

theorem gradient_pigeonhole : pigeonholeCheck = true := by rfl

/-- §4 branch A of (3^9)xprism: the partner-count system at a P1-block;
    v < 3 = the id-cycle partner, x over P1-classes, y over P2-classes.
    THE UNIFIED INVARIANT (found in formalization): every solution of
    the six point equations has sum x ≡ 1 (mod 3) — against the
    required sum x = 3. Both facts as one kernel check. -/
def brAB (v x1 x2 x3 y1 y2 y3 : Nat) : Bool :=
  ((if v == 0 then 1 else 0) + x1 + y1 == 3) &&
  ((if v == 1 then 1 else 0) + x2 + y2 == 2) &&
  ((if v == 2 then 1 else 0) + x3 + y3 == 3) &&
  ((if v == 0 then 1 else 0) + x3 + y2 == 2) &&
  ((if v == 1 then 1 else 0) + x1 + y3 == 3) &&
  ((if v == 2 then 1 else 0) + x2 + y1 == 3)

def branchACheck : Bool :=
  (range 3).all fun v =>
  (range 4).all fun x1 => (range 4).all fun x2 => (range 4).all fun x3 =>
  (range 5).all fun y1 => (range 5).all fun y2 => (range 5).all fun y3 =>
    !(brAB v x1 x2 x3 y1 y2 y3) || ((x1 + x2 + x3) % 3 == 1)

theorem branchA_invariant : branchACheck = true := by rfl

/-- corollary check: no solution attains the required sum x = 3. -/
def branchAEmptyCheck : Bool :=
  (range 3).all fun v =>
  (range 4).all fun x1 => (range 4).all fun x2 => (range 4).all fun x3 =>
  (range 5).all fun y1 => (range 5).all fun y2 => (range 5).all fun y3 =>
    !(brAB v x1 x2 x3 y1 y2 y3 && (x1 + x2 + x3 == 3))

theorem branchA_empty : branchAEmptyCheck = true := by rfl
