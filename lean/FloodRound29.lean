/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodRound29.lean — kernel-verified finite cores of Rounds 29/30/32
   (mathlib-free; Boolean exhaustives closed by rfl).

   §1 two perfect matchings of K6 always meet in total weight 6, and
      every row meets weight 2 (the s-ledger of thm:exhaust2 /
      thm:jmatrix's anchor), quantified over ALL 15x15 matching pairs.
   §2 the j-matrix law teeth (thm:jmatrix): j >= 0 kills unmatched
      s = 2 pairs; j <= 3 forces r >= 2 - s on matched pairs; any
      j > 2 - s must be matched.  Relay row-sums: each relay path
      lands on exactly one target.
   §3 exact-saturation invisibility (thm:satC9): a same-label pair at
      cycle-distance 2 admits no chord, no mixed walk, no common chord
      neighbour.
   §4 the Gram/MOLS core (thm:gram): NO THREE pairwise-orthogonal
      Latin squares of order 3 exist (N(3) = 2, so the OA(9,6,3,2)
      demanded by six orthogonal fibre partitions fails already at
      three columns), quantified over ALL 3^9 grids; anchor: an
      orthogonal pair exists.  kappa anchors: identical partitions
      give sum (j-1)^2 = 18 (kappa = 2), orthogonal give 0.
   §5 beta-matching cap (lem:betamatch): joint fibre count 3 beats the
      unmatched cap 2 - s - r.
   §6 the (3^9)xprism supply arithmetic (thm:39prism): verticals once
      + skews four times admit exactly the two branches
      A = {id, P1^4, P2^4} and B = {t1, t2, t3, P1^3, P2^3}. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 matchings of K6 meet in weight 6 ---------- -/
/- edges of K6 as (lo, hi); all 15. -/
def edges6 : List (Nat × Nat) :=
  (range 6).flatMap fun i => ((range 6).filter (fun j => i < j)).map fun j => (i, j)

/-- perfect matchings = 3-subsets of edges covering every point once. -/
def covers (t : List (Nat × Nat)) : Bool :=
  (range 6).all fun p =>
    (t.filter (fun e => p == e.1 || p == e.2)).length == 1

def pms : List (List (Nat × Nat)) :=
  (edges6.flatMap fun a => edges6.flatMap fun b => edges6.map fun c => [a, b, c])
    |>.filter (fun t =>
      match t with
      | [a, b, c] =>
        (a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) &&
        (b.1 < c.1 || (b.1 == c.1 && b.2 < c.2)) && covers t
      | _ => false)

theorem pms_count : pms.length = 15 := by rfl

def sxy (e f : Nat × Nat) : Nat :=
  (if e.1 == f.1 || e.1 == f.2 then 1 else 0) +
  (if e.2 == f.1 || e.2 == f.2 then 1 else 0)

/-- total meeting weight of two perfect matchings is always 6. -/
def meet6Check : Bool :=
  pms.all fun M1 => pms.all fun M2 =>
    (M1.flatMap fun e => M2.map fun f => sxy e f).foldl (· + ·) 0 == 6

theorem matchings_meet_six : meet6Check = true := by rfl

/-- and every single row meets weight 2 (the point-wise s-ledger). -/
def rowMeet2Check : Bool :=
  pms.all fun M1 => pms.all fun M2 => M1.all fun e =>
    (M2.map fun f => sxy e f).foldl (· + ·) 0 == 2

theorem matchings_row_two : rowMeet2Check = true := by rfl

/- ---------- §2 the j-matrix law teeth ---------- -/
/- j = 5 - s - r (matched), 2 - s - r (unmatched), as Int; the physical
   window is 0 <= j <= 3. -/
def jval (matched : Bool) (s r : Nat) : Int :=
  (if matched then 5 else 2) - (s : Int) - (r : Int)

def jTeethCheck : Bool :=
  [true, false].all fun matched =>
  (range 3).all fun s => (range 5).all fun r =>
    -- tooth 1: unmatched with s = 2 and j >= 0 forces r = 0, j = 0
    (!( !matched && s == 2 && decide (0 ≤ jval matched s r)) ||
      (r == 0 && jval matched s r == 0)) &&
    -- tooth 2: matched with j <= 3 forces r + s >= 2
    (!(matched && decide (jval matched s r ≤ 3)) || (2 ≤ r + s)) &&
    -- tooth 3: j > 2 - s is impossible unmatched
    (!(!matched) || decide (jval matched s r ≤ 2 - (s : Int)))

theorem jmatrix_teeth : jTeethCheck = true := by rfl

/- relays: composing two matchings-as-bijections lands each block on
   exactly one target, so each of the four relay cycles contributes
   exactly 1 to a row sum: sum_{c'} r_{cc'} = 4.  S3 encoding as in
   FloodClassKills. -/
def act (a p : Nat) : Nat :=
  match a, p with
  | 0, p => p
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 2
  | 4, 0 => 2 | 4, 1 => 1 | 4, 2 => 0
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1
  | _, p => p

def relayRowCheck : Bool :=
  (range 6).all fun sg => (range 6).all fun tu => (range 3).all fun c =>
    ((range 3).filter (fun c' => act tu (act sg c) == c')).length == 1

theorem relay_row_sum : relayRowCheck = true := by rfl

/- ---------- §3 invisibility at same-label distance 2 ---------- -/
/- res = 6 - s - D - 4[dist2] - 2 mixed - common >= 0 with s = 2,
   dist = 2 forces D = mixed = common = 0. -/
def invisCheck : Bool :=
  (range 3).all fun dchord => (range 4).all fun mixed => (range 4).all fun common =>
    !(decide (0 ≤ (6 - 2 - (dchord : Int) - 4 - 2 * (mixed : Int) - (common : Int)))) ||
      (dchord == 0 && mixed == 0 && common == 0)

theorem invisibility_forced : invisCheck = true := by rfl

/- ---------- §4 the Gram/MOLS core ---------- -/
/- grids over F3: g < 3^9 encodes L(i,j) = g / 3^(3i+j) mod 3. -/
def cell (g i j : Nat) : Nat := g / (3 ^ (3 * i + j)) % 3

def isLatin (g : Nat) : Bool :=
  (range 3).all fun i =>
    ((range 3).all fun v => ((range 3).filter (fun j => cell g i j == v)).length == 1) &&
    ((range 3).all fun v => ((range 3).filter (fun j => cell g j i == v)).length == 1)

def latins : List Nat := (range 19683).filter isLatin

theorem latin3_count : latins.length = 12 := by rfl

/-- orthogonality: the 9 ordered value-pairs are pairwise distinct. -/
def orth (g h : Nat) : Bool :=
  (range 9).all fun code =>
    ((range 3).flatMap fun i => (range 3).filter fun j =>
      cell g i j * 3 + cell h i j == code).length == 1

/-- N(3) = 2: no three pairwise-orthogonal Latin squares of order 3 ---
    a fortiori no OA(9,6,3,2), the design demanded by six pairwise
    orthogonal balanced ternary fibre coordinates (thm:gram). -/
def noThreeMOLSCheck : Bool :=
  latins.all fun a => latins.all fun b => latins.all fun c =>
    !(a < b && b < c) || !(orth a b && orth a c && orth b c)

theorem no_three_mols : noThreeMOLSCheck = true := by rfl

/-- anchor: an orthogonal PAIR does exist (N(3) = 2 is sharp). -/
def somePairCheck : Bool :=
  latins.any fun a => latins.any fun b => a < b && orth a b

theorem two_mols_exist : somePairCheck = true := by rfl

/-- kappa anchors: identical partitions have j-matrix 3I, giving
    sum (j-1)^2 = 3*4 + 6*1 = 18 (kappa = 2 after /9); orthogonal
    partitions have all j = 1, giving 0. Gram chain: tr S = 12 on
    dimension 8 gives sum kappa >= (144/8 - 12)/2 = 3, i.e. 27 after
    the factor 9. -/
theorem kappa_anchors :
    3 * (3 - 1) ^ 2 + 6 * (0 - 1 : Int) ^ 2 = 18 ∧ (18 : Nat) / 9 = 2 ∧
    (144 : Nat) / 8 = 18 ∧ ((18 : Int) - 12) / 2 = 3 ∧ (9 : Nat) * 3 = 27 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

/- ---------- §5 the beta-matching cap ---------- -/
/- two vertical-full fibres share the three verticals, so j >= 3; the
   unmatched cap is j = 2 - s - r <= 2.  With s, r >= 0 the pair MUST
   be matched. -/
def betaCapCheck : Bool :=
  (range 3).all fun s => (range 5).all fun r =>
    !(decide ((3 : Int) ≤ jval false s r))

theorem beta_forces_matched : betaCapCheck = true := by rfl

/- ---------- §6 the (3^9) supply branches ---------- -/
/- matchings id, t1, t2, t3, P1, P2 with multiplicities; per-vertical
   supply: id + t_i = 1 for each vertical i; per-skew supply: each of
   the six skew edges is used 4 times.  Skew memberships: t_i uses the
   two skews avoiding column i's letters... concretely, with skews
   labeled by S3 images: t1 = {s23, s32-type}, encode instead by the
   exact incidence: each t_i contains 2 skews, P1 and P2 contain 3
   each, and each skew lies in exactly one t and either P1 or P2:
   skew equations: n_{t(s)} + n_{P(s)} = 4. -/
def branchCheck : Bool :=
  -- step 1 forces nid, nti <= 1 (proved below); reduced box here
  (range 2).all fun nid =>
  (range 2).all fun nt1 => (range 2).all fun nt2 => (range 2).all fun nt3 =>
  (range 10).all fun np1 => (range 10).all fun np2 =>
    !(nid + nt1 == 1 && nid + nt2 == 1 && nid + nt3 == 1 &&
      nt1 + np1 == 4 && nt2 + np1 == 4 && nt3 + np1 == 4 &&
      nt1 + np2 == 4 && nt2 + np2 == 4 && nt3 + np2 == 4 &&
      nid + nt1 + nt2 + nt3 + np1 + np2 == 9) ||
    ((nid == 1 && nt1 == 0 && nt2 == 0 && nt3 == 0 && np1 == 4 && np2 == 4) ||
     (nid == 0 && nt1 == 1 && nt2 == 1 && nt3 == 1 && np1 == 3 && np2 == 3))

theorem supply_two_branches : branchCheck = true := by rfl

/-- step 1: the vertical equation over the full box forces both
    multiplicities into {0,1}. -/
def verticalBoxCheck : Bool :=
  (range 10).all fun a => (range 10).all fun b =>
    !(a + b == 1) || (a ≤ 1 && b ≤ 1)

theorem vertical_forces_01 : verticalBoxCheck = true := by rfl

/- grounding of the supply incidences in the actual six prism
   matchings (same encoding as FloodCellStructures): id carries all
   three verticals; each t_i exactly one, each distinct; P1, P2 none;
   each skew label lies in exactly one t and exactly one P. -/
def pmatchings : List (List (Nat × Nat)) :=
  [ [(0,3),(1,4),(2,5)],                 -- id
    [(0,3),(1,5),(2,4)],                 -- t1
    [(1,4),(0,5),(2,3)],                 -- t2
    [(2,5),(0,4),(1,3)],                 -- t3
    [(0,4),(1,5),(2,3)],                 -- P1
    [(0,5),(1,3),(2,4)] ]                -- P2

def isVert (e : Nat × Nat) : Bool := e.2 == e.1 + 3

def hasLab (M : List (Nat × Nat)) (e : Nat × Nat) : Bool :=
  M.any fun f => f == e

def skews : List (Nat × Nat) :=
  (range 3).flatMap fun a =>
    ((range 3).filter (fun b => b != a)).map fun b => (a, b + 3)

def incidenceCheck : Bool :=
  -- verticals: id all three; t1,t2,t3 one each, pairwise distinct; P none
  ((range 3).all fun i => hasLab (pmatchings.getD 0 []) (i, i + 3)) &&
  ((range 3).all fun i =>
    ((pmatchings.drop 1).take 3 |>.filter (fun M => hasLab M (i, i + 3))).length == 1) &&
  ((pmatchings.drop 4).all fun M => (range 3).all fun i => !(hasLab M (i, i + 3))) &&
  -- skews: exactly one t and exactly one P contain each
  (skews.all fun e =>
    (((pmatchings.drop 1).take 3 |>.filter (fun M => hasLab M e)).length == 1) &&
    (((pmatchings.drop 4) |>.filter (fun M => hasLab M e)).length == 1))

theorem supply_incidence : incidenceCheck = true := by rfl
