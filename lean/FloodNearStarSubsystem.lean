/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/- FloodNearStarSubsystem.lean — kernel-verified finite cores of the
   near-star SINGLETON SUBSYSTEM analysis (agent-reports/
   nearstar-integrality.md): the exact subsystem laws, the forced
   one-parameter size-profile families, and the zero-slack packings.
   Mathlib-free; rfl/decide.

   §1 the singleton laws: row sum 13 = 14 − 1; hub-internal mass
      3 = 6 − 3; point-class sums 5 = 6 − 1; and the two-2-entries
      law: ΣD = 14 − m with ΣD² = 18 − m and entries ≤ 2 forces
      EXACTLY two 2-entries in every block row.
   §2 the zero-slack packings: Σ_{j∉H} (6 − m_j) = 70 = 7·10 (every
      hub column has outward mass exactly 10, split 5/5 by side:
      35 = 7·5).
   §3 THE FORCED SIZE-PROFILE FAMILIES: over the full box, the three
      cell equations (20 columns, Σm = 50, pair coverage 45/44/42 for
      hub types P1/P2/P3) admit exactly the one-parameter families
      (5−q, 3q, 15−3q, q) / (4−q, 2+3q, 14−3q, q) / (2−q, 6+3q,
      12−3q, q), with the census anchors cell 15 = (2,6,12,0) [P3]
      and cell 28 = (1,12,3,4) [P1]. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def range (n : Nat) : List Nat := List.range n

/- ---------- §1 singleton laws ---------- -/
theorem singleton_laws :
    14 - 1 = 13 ∧ 6 - 3 = 3 ∧ 6 - 1 = 5 ∧ 6 - 0 = 6 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- the two-2s law: nonneg integer entry counts (n1 ones, n2 twos)
    with n1 + 2n2 = 14 − m and n1 + 4n2 = 18 − m force n2 = 2,
    for every label size m ≤ 4. -/
def twoTwosCheck : Bool :=
  (range 5).all fun m => (range 21).all fun n1 => (range 11).all fun n2 =>
    !(n1 + 2 * n2 == 14 - m && n1 + 4 * n2 == 18 - m) || (n2 == 2)

theorem two_twos_law : twoTwosCheck = true := by rfl

/- ---------- §2 zero-slack packings ---------- -/
/-- Σ_{j∉H} (6 − m_j) over any size profile with 20 columns and
    Σm = 50 equals 120 − 50 = 70 = 7·10; sides split 35 = 7·5. -/
theorem packing_identities :
    20 * 6 - 50 = 70 ∧ 7 * 10 = 70 ∧ 7 * 5 = 35 ∧ 70 = 35 + 35 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/- ---------- §3 the size-profile families ---------- -/
/- equations per hub type: n1+n2+n3+n4 = 20; n1+2n2+3n3+4n4 = 50;
   n2+3n3+6n4 = P with P = 45 (P1), 44 (P2), 42 (P3). -/
def familyCheck (P c1 c2 c3 : Nat) : Bool :=
  (range 21).all fun n1 => (range 21).all fun n2 =>
  (range 21).all fun n3 => (range 21).all fun n4 =>
    !(n1 + n2 + n3 + n4 == 20 && n1 + 2 * n2 + 3 * n3 + 4 * n4 == 50 &&
      n2 + 3 * n3 + 6 * n4 == P) ||
    (n1 + n4 == c1 && n2 == 3 * n4 + c2 && n3 + 3 * n4 == c3)

/-- P1: (5−q, 3q, 15−3q, q). -/
theorem family_P1 : familyCheck 45 5 0 15 = true := by rfl

/-- P2: (4−q, 2+3q, 14−3q, q). -/
theorem family_P2 : familyCheck 44 4 2 14 = true := by rfl

/-- P3: (2−q, 6+3q, 12−3q, q). -/
theorem family_P3 : familyCheck 42 2 6 12 = true := by rfl

/-- census anchors: cell 15 (P3, q = 0) and cell 28 (P1, q = 4)
    satisfy their type equations exactly. -/
theorem census_anchors :
    (2 + 6 + 12 + 0 = 20 ∧ 2 + 2 * 6 + 3 * 12 + 4 * 0 = 50 ∧
     6 + 3 * 12 + 6 * 0 = 42) ∧
    (1 + 12 + 3 + 4 = 20 ∧ 1 + 2 * 12 + 3 * 3 + 4 * 4 = 50 ∧
     12 + 3 * 3 + 6 * 4 = 45) := by
  refine ⟨⟨by rfl, by rfl, by rfl⟩, by rfl, by rfl, by rfl⟩

/-- and the family forms recover them: q = 0 in P3 gives (2,6,12,0);
    q = 4 in P1 gives (1,12,3,4). -/
theorem family_recovers_anchors :
    (2 - 0 = 2 ∧ 6 + 3 * 0 = 6 ∧ 12 - 3 * 0 = 12) ∧
    (5 - 4 = 1 ∧ 3 * 4 = 12 ∧ 15 - 3 * 4 = 3) := by
  refine ⟨⟨by rfl, by rfl, by rfl⟩, by rfl, by rfl, by rfl⟩
