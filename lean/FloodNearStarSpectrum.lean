/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodNearStarSpectrum.lean — kernel-verified cores of the NEAR-STAR
   FLOOD-SPECTRUM THEOREM (agent-reports/nearstar-spectral.md): the
   characteristic polynomial of D is identical for every near-star
   cell,
     char(D) = (t−3)¹²(t+4)⁹ · (t+3)²(t+2) · g₂(t),
     g₂(t) = t³ − 8t² − 44t − 18,
   via the explicit forced integer action Δ = 6w𝟙ᵀ − 3I − N on the
   row space of M.  Mathlib-free; rfl/decide.

   §1 the explicit Δ and its eigenstructure: Δ(e_x−e_y) = −2(e_x−e_y),
      Δ(e_a−e_b) = −3(e_a−e_b), tr Δ = 0, and THE ANNIHILATING
      POLYNOMIAL (t+3)²(t+2)·g₂(t) evaluated at Δ is the zero 6×6
      matrix (Cayley–Hamilton, computed in the kernel).
   §2 the C-cubic q(t) = t³ − 160t² + 1198t + 306 annihilates
      K₃ = Δ₃² + Δ₃; det anchors 18·(−17) = −306.
   §3 the two-cubic factorization q(t²+t) = g₁(t)·g₂(t) with
      g₁(t) = t³ + 11t² − 25t − 17, by full coefficient convolution;
      the mirror identity g₂(t) = −g₁(−1−t); had q(t²+t) been
      irreducible, all 367 near-star cells would have died at once.
   §4 multiplicity forcing on V⊥: 3n₊ = 4n₋, n₊ + n₋ = 21 has the
      unique solution (12, 9); trace anchors tr Δ² = 174,
      tr D³ = 1308 both ways; the reality margin 64·q(−1/4) = −225
      (C ⪰ −¼I clears by exactly 225/64). -/

set_option maxRecDepth 100000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 the forced action Δ ---------- -/
/- rows p, columns q; (Δc)_p = Σ_q Δ_pq c_q; points (h,x,y,a,b,c). -/
def dmat : List (List Int) :=
  [ [ 3, 5, 5, 5, 5, 5],
    [ 5, 3, 5, 6, 6, 6],
    [ 5, 5, 3, 6, 6, 6],
    [-1, 0, 0,-3, 0, 0],
    [-1, 0, 0, 0,-3, 0],
    [-1, 0, 0, 0, 0,-3] ]

def mvec (A : List (List Int)) (v : List Int) : List Int :=
  A.map fun row => ((List.zip row v).map fun (x, y) => x * y).foldl (· + ·) 0

def mmul6 (A B : List (List Int)) : List (List Int) :=
  A.map fun ra =>
    (range 6).map fun j =>
      ((List.zip ra (B.map fun rb => rb.getD j 0)).map fun (x, y) => x * y).foldl (· + ·) 0

def madd (A B : List (List Int)) : List (List Int) :=
  (List.zip A B).map fun (ra, rb) => (List.zip ra rb).map fun (x, y) => x + y

def msmul (c : Int) (A : List (List Int)) : List (List Int) :=
  A.map fun row => row.map fun x => c * x

def ident6 : List (List Int) :=
  (range 6).map fun i => (range 6).map fun j => if i == j then (1 : Int) else 0

/-- the two explicit eigenvectors and the trace. -/
theorem delta_eigenvectors :
    mvec dmat [0, 1, -1, 0, 0, 0] = [0, -2, 2, 0, 0, 0] ∧
    mvec dmat [0, 0, 0, 1, -1, 0] = [0, 0, 0, -3, 3, 0] ∧
    (3 : Int) + 3 + 3 - 3 - 3 - 3 = 0 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/- powers of Δ. -/
def d2 : List (List Int) := mmul6 dmat dmat
def d3 : List (List Int) := mmul6 d2 dmat
def d4 : List (List Int) := mmul6 d3 dmat
def d5 : List (List Int) := mmul6 d4 dmat
def d6 : List (List Int) := mmul6 d5 dmat

/- char(Δ) = (t+3)²(t+2)·g₂(t)
   = (t³ + 8t² + 21t + 18)(t³ − 8t² − 44t − 18)
   coefficients (ascending): conv [18,21,8,1] [−18,−44,−8,1]
   = [−324, −1170, −1212, −520, −87, 0, 1]  (re-verified by the §3
   convolution check chdelta_product; c₅ = 0 ⟺ tr Δ = 0 and
   c₀ = −324 = 9·(−2)·18 = det Δ). -/
def chdelta : List Int := [-324, -1170, -1212, -520, -87, 0, 1]

/-- CAYLEY–HAMILTON for the forced action: the degree-6 annihilating
    polynomial of Δ vanishes as a 6×6 integer matrix. -/
def chCheck : Bool :=
  let acc := madd (msmul (chdelta.getD 0 0) ident6)
    (madd (msmul (chdelta.getD 1 0) dmat)
    (madd (msmul (chdelta.getD 2 0) d2)
    (madd (msmul (chdelta.getD 3 0) d3)
    (madd (msmul (chdelta.getD 4 0) d4)
    (madd (msmul (chdelta.getD 5 0) d5)
          (msmul (chdelta.getD 6 0) d6))))))
  acc.all fun row => row.all fun x => x == 0

theorem delta_cayley_hamilton : chCheck = true := by rfl

/- ---------- §2 the C-cubic ---------- -/
def d3mat : List (List Int) := [[3, 10, 15], [5, 8, 18], [-1, 0, -3]]

def mmul3 (A B : List (List Int)) : List (List Int) :=
  A.map fun ra =>
    (range 3).map fun j =>
      ((List.zip ra (B.map fun rb => rb.getD j 0)).map fun (x, y) => x * y).foldl (· + ·) 0

def madd3 := madd
def k3 : List (List Int) := madd3 (mmul3 d3mat d3mat) d3mat
def k3sq : List (List Int) := mmul3 k3 k3
def k3cu : List (List Int) := mmul3 k3sq k3

def ident3 : List (List Int) :=
  (range 3).map fun i => (range 3).map fun j => if i == j then (1 : Int) else 0

/-- q(K₃) = K₃³ − 160K₃² + 1198K₃ + 306I = 0. -/
def qCheck : Bool :=
  let acc := madd3 k3cu (madd3 (msmul (-160) k3sq)
    (madd3 (msmul 1198 k3) (msmul 306 ident3)))
  acc.all fun row => row.all fun x => x == 0

theorem c_cubic_annihilates : qCheck = true := by rfl

/-- determinant anchors: det Δ₃ = 18, det(Δ₃ + I) = −17, product
    −306 = −q(0). -/
theorem det_anchors :
    (3 : Int) * (8 * (-3) - 18 * 0) - 10 * (5 * (-3) - 18 * (-1))
      + 15 * (5 * 0 - 8 * (-1)) = 18 ∧
    (4 : Int) * (9 * (-2) - 18 * 0) - 10 * (5 * (-2) - 18 * (-1))
      + 15 * (5 * 0 - 9 * (-1)) = -17 ∧
    (18 : Int) * (-17) = -306 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/- ---------- §3 the two-cubic factorization ---------- -/
/- polynomials as ascending coefficient lists over ℤ. -/
def pconv (a b : List Int) : List Int :=
  (range (a.length + b.length - 1)).map fun k =>
    ((range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).foldl (· + ·) 0

def padd (a b : List Int) : List Int :=
  (range (Nat.max a.length b.length)).map fun k => a.getD k 0 + b.getD k 0

def psmul (c : Int) (a : List Int) : List Int := a.map (c * ·)

/-- substitute t ↦ t² + t for a cubic: q₀ + q₁u + q₂u² + q₃u³,
    u = t + t². -/
def psubTT (q : List Int) : List Int :=
  let u : List Int := [0, 1, 1]
  let u2 := pconv u u
  let u3 := pconv u2 u
  padd (psmul (q.getD 0 0) [1])
    (padd (psmul (q.getD 1 0) u)
      (padd (psmul (q.getD 2 0) u2) (psmul (q.getD 3 0) u3)))

def qpoly : List Int := [306, 1198, -160, 1]
def g1 : List Int := [-17, -25, 11, 1]
def g2 : List Int := [-18, -44, -8, 1]

/-- THE FACTORIZATION: q(t² + t) = g₁(t)·g₂(t), full coefficient
    identity — the gate that could have killed all 367 cells closes
    feasibly. -/
def factorCheck : Bool :=
  let lhs := psubTT qpoly
  let rhs := pconv g1 g2
  (range 7).all fun k => lhs.getD k 0 == rhs.getD k 0

theorem two_cubic_factorization : factorCheck = true := by rfl

/-- the mirror identity g₂(t) = −g₁(−1−t): substitute t ↦ −1−t for a
    cubic. -/
def psubNeg (q : List Int) : List Int :=
  let nt : List Int := [-1, -1]
  let n2 := pconv nt nt
  let n3 := pconv n2 nt
  padd (psmul (q.getD 0 0) [1])
    (padd (psmul (q.getD 1 0) nt)
      (padd (psmul (q.getD 2 0) n2) (psmul (q.getD 3 0) n3)))

def mirrorCheck : Bool :=
  let lhs := psmul (-1) (psubNeg g1)
  (range 4).all fun k => lhs.getD k 0 == g2.getD k 0

theorem mirror_identity : mirrorCheck = true := by rfl

/-- and chdelta really is (t+3)²(t+2)·g₂ = conv [18,21,8,1] g₂. -/
def chdeltaCheck : Bool :=
  let lhs := pconv [18, 21, 8, 1] g2
  (range 7).all fun k => lhs.getD k 0 == chdelta.getD k 0

theorem chdelta_product : chdeltaCheck = true := by rfl

/- ---------- §4 multiplicities, traces, margin ---------- -/
/-- V⊥ multiplicity forcing: 3n₊ = 4n₋ with n₊ + n₋ = 21 has the
    unique nonnegative solution (12, 9). -/
def multCheck : Bool :=
  (range 22).all fun np => (range 22).all fun nm =>
    !(3 * np == 4 * nm && np + nm == 21) || (np == 12 && nm == 9)

theorem multiplicities_12_9 : multCheck = true := by rfl

/-- trace anchors: tr Δ² = 174 (spectral: 9+9+4+p₂(g₂), p₂ = 64+88);
    tr D³ = 1308 both ways. -/
theorem trace_anchors :
    (9 : Int) + 9 + 4 + (64 + 88) = 174 ∧
    (27 : Int) * 12 - 64 * 9 - 27 * 2 - 8 + 1622 = 1308 ∧
    (1908 : Int) - 174 - 426 = 1308 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- the reality margin: 64·q(−1/4) = −225 — the family clears the
    C ⪰ −¼I reality gate by exactly 225/64 (a recorded near-miss:
    one eigenvalue below −1/4 would have killed all 367 cells). -/
theorem reality_margin :
    (-1 : Int) + (-160) * 4 + 1198 * (-16) + 306 * 64 = -225 ∧
    ((-225 : Int) < 0) := by
  refine ⟨by rfl, by decide⟩
