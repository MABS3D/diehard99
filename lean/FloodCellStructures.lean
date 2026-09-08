/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodCellStructures.lean — kernel-verified finite cores of Rounds
   30/36/38 (mathlib-free; Boolean exhaustives closed by rfl).

   §1 the prism w-tables of the partner-count law (lem:wtable).
   §2 the dominant-vertex law over ALL hub skeletons: a degree-5 vertex
      forces every other degree <= 2, via coverage 2 - deg (thm:domvertex).
   §3 the (5,2,2,2,2,1) family: the side-type counts are forced to 5
      each, and the a-decorations satisfy t13 = t24, t14 = t23 (the
      one-parameter q reduction).
   §4 the t=27 mirror: cycle types of six blocks are {6} and {3,3}
      only; e_N <= 135 with rigid equality (all columns 9). -/

set_option maxRecDepth 100000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 prism w-tables ---------- -/
/- points 0,1,2 = unprimed; 3,4,5 = primed (i' = i+3).
   prism adjacency: triangles {0,1,2}, {3,4,5}; verticals (i, i+3). -/
def padj (p q : Nat) : Bool :=
  (p < 3 && q < 3 && p != q) ||
  (3 ≤ p && p < 6 && 3 ≤ q && q < 6 && p != q) ||
  (p < 3 && q == p + 3) || (q < 3 && p == q + 3)

/- the six matchings as label triples; labels as (lo, hi) pairs. -/
def matchings : List (List (Nat × Nat)) :=
  [ [(0,3),(1,4),(2,5)],                 -- id
    [(0,3),(1,5),(2,4)],                 -- t1
    [(1,4),(0,5),(2,3)],                 -- t2
    [(2,5),(0,4),(1,3)],                 -- t3
    [(0,4),(1,5),(2,3)],                 -- P1
    [(0,5),(1,3),(2,4)] ]                -- P2

def inLab (a : Nat) (e : Nat × Nat) : Bool := a == e.1 || a == e.2

def wval (M : List (Nat × Nat)) (e : Nat × Nat) (a : Nat) : Int :=
  (6 : Int) - (if padj e.1 a then 1 else 0) - (if padj e.2 a then 1 else 0)
  - (if inLab a e then 3 else 0)
  - 2 * ((M.filter (fun m => m != e && inLab a m)).length)

/- claimed table: vertical {p,p+3}: 2 at own points, 3 elsewhere;
   skew {p,q'}: 3 at own, 2 at the twins (q and p+3), 3 at third pair. -/
def wclaim (e : Nat × Nat) (a : Nat) : Int :=
  if e.2 == e.1 + 3 then (if inLab a e then 2 else 3)
  else if inLab a e then 3
  else if a == e.2 - 3 || a == e.1 + 3 then 2
  else 3

def wtableCheck : Bool :=
  matchings.all fun M => M.all fun e =>
    (range 6).all fun a => wval M e a == wclaim e a

theorem prism_wtables : wtableCheck = true := by rfl

/- ---------- §2 the dominant-vertex law ---------- -/
/- skeletons: vertex 5 = hub adjacent to 0..4; g < 1024 encodes the
   graph on {0..4} by bits for pairs (i,j), i<j. coverage of {hub,q} is
   6 - 5*adj - #common = 6 - 5 - deg_g(q) = 1 - deg_g(q) + ... :
   common nbrs of hub and q = all neighbours of q other than hub
   = deg_g(q); adjacency hub-q always: coverage = 6 - 5 - deg_g(q).
   nonnegativity forces deg_g(q) <= 1... the skeleton degree of q is
   deg_g(q) + 1 (the hub edge): the law: skeleton degree <= 2. -/
def bitIdx (i j : Nat) : Nat :=
  -- pairs over {0..4}, i<j, lex index
  if i == 0 then j - 1
  else if i == 1 then 3 + (j - 2)
  else if i == 2 then 6 + (j - 3)
  else 9

def gadj (g i j : Nat) : Bool :=
  if i == j then false
  else if i < j then g >>> (bitIdx i j) &&& 1 == 1
  else g >>> (bitIdx j i) &&& 1 == 1

def gdeg (g q : Nat) : Nat :=
  ((range 5).filter (fun j => gadj g q j)).length

/-- common neighbours of the hub and q in the skeleton: every other
    vertex adjacent to q (the hub sees everything). -/
def commonHub (g q : Nat) : Nat :=
  ((range 5).filter (fun z => z != q && gadj g q z)).length

/-- coverage lambda(h,q) = 6 - 5*[adjacent] - #common, as an Int. -/
def covHub (g q : Nat) : Int := 6 - 5 - (commonHub g q : Int)

/-- over ALL 1024 hub skeletons: the coverage identity
    lambda(h,q) = 1 - deg_g(q) = 2 - (skeleton degree of q), and
    nonnegativity forces skeleton degree <= 2. -/
def domVertexCheck : Bool :=
  (range 1024).all fun g => (range 5).all fun q =>
    (covHub g q == 1 - (gdeg g q : Int)) &&
    (decide (0 ≤ covHub g q) == decide (gdeg g q + 1 ≤ 2))

theorem dominant_vertex_law : domVertexCheck = true := by rfl

/- ---------- §3 the (5,2,2,2,2,1) family forcing ---------- -/
/- side types (i,j), i in {1,2}, j in {3,4}: counts n13 n14 n23 n24;
   budgets: each x-vertex in 10 non-hub columns; cross-pair coverage 5.
   forcing: all four counts equal 5. -/
def familyCountCheck : Bool :=
  (range 11).all fun n13 => (range 11).all fun n14 =>
  (range 11).all fun n23 => (range 11).all fun n24 =>
    !(n13 + n14 == 10 && n23 + n24 == 10 &&
      n13 + n23 == 10 && n14 + n24 == 10 && n13 == 5) ||
      (n14 == 5 && n23 == 5 && n24 == 5)

/- with the coverage lambda(x1,x3) = 5 identified as n13 = 5, all four
   counts are forced; the a-decorations then satisfy the mirror system. -/
def familyDecorCheck : Bool :=
  (range 6).all fun t13 => (range 6).all fun t14 =>
  (range 6).all fun t23 => (range 6).all fun t24 =>
    !(t13 + t14 == 5 && t23 + t24 == 5 &&
      t13 + t23 == 5 && t14 + t24 == 5) ||
      (t13 == t24 && t14 == t23 && t14 == 5 - t13)

theorem family_counts_forced : familyCountCheck = true := by rfl
theorem family_one_parameter : familyDecorCheck = true := by rfl

/- ---------- §4 the t=27 mirror ---------- -/
/- cycle types on six blocks: partitions of 6, parts >= 3, no part 4:
   exactly {6} and {3,3}. encoded over part multisets (a,b) a>=b. -/
def mirrorTypesCheck : Bool :=
  (range 7).all fun a => (range 7).all fun b =>
    !(3 ≤ a && b ≤ a && (b == 0 || 3 ≤ b) && a + b == 6 && a != 4 && b != 4) ||
      ((a == 6 && b == 0) || (a == 3 && b == 3))

theorem mirror_two_types : mirrorTypesCheck = true := by rfl

/- the 135 boundary: columns c_i in {9, 10} (>= 9 from the <= 1
   block-A-edge law, <= 10 from deg_A >= 0), sum c = 324 - 2 e_N:
   hence e_N <= 135, with equality iff all c = 9. -/
def cols : List Nat := [9, 10]

def boundary135Check : Bool :=
  cols.all fun c0 => cols.all fun c1 => cols.all fun c2 =>
  cols.all fun c3 => cols.all fun c4 => cols.all fun c5 =>
    (54 ≤ c0 + c1 + c2 + c3 + c4 + c5) &&
    (!(c0 + c1 + c2 + c3 + c4 + c5 == 54) ||
      (c0 == 9 && c1 == 9 && c2 == 9 && c3 == 9 && c4 == 9 && c5 == 9))

theorem boundary_135_rigid : boundary135Check = true := by rfl
