/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodSpectrumCore.lean — formal verification of the integer-arithmetic core of
the Flood Spectrum theorems (flood-spectrum.tex, rounds 1–4), for the empty-
skeleton t = 6 quotient of a putative srg(99,14,1,2).

DESIGN. Mathlib-free (Lean 4 core only), ZERO sorries, ZERO axioms: this file
contains exactly what it proves. The two classical bridges that connect these
integer facts to the spectral statements are NOT formalized here; they are:

  (B1) Cauchy interlacing: for an orthonormal compression Q = Pᵀ D P,
       λ_i(Q) ≤ λ_i(D); applied to spec(D) = {θ₊, 3¹², θ₋, (−3)⁵, (−4)⁸},
       θ± = (11 ± √145)/2, it yields "Q − 3I has ≤ 1 positive eigenvalue"
       and the trace cap  tr Q ≤ θ₊ + 3(r−1).
  (B2) Sylvester's law of inertia: congruence by diag(√ℓᵢ) preserves
       signature, turning Q − 3I into the integer matrix E*.

Everything downstream of (B1)+(B2) that the paper reduces to integer
arithmetic is proved below. Section numbering follows the paper.
-/

namespace Flood

/-! ## §1  The Flood Spectrum Theorem — arithmetic core -/

/-- The universal R-block [[174,432],[−12,−30]]: trace 144, determinant −36. -/
theorem R_block_trace_det :
    (174 : Int) + (-30) = 144 ∧ (174 : Int) * (-30) - 432 * (-12) = -36 := by
  decide

/-- Forcing of D|_R = [[14,36],[−1,−3]]: from S²+S = G′|_R, entries (1,1) and
(2,1) determine α, β, and entries (1,2), (2,2) then hold identically. -/
theorem R_block_forced (α β : Int)
    (h11 : 210 - α = 174) (h21 : -15 - β = -12) :
    α = 36 ∧ β = -3 ∧ α * (15 + β) = 432 ∧ β * β + β - α = -30 := by
  refine ⟨by omega, by omega, ?_, ?_⟩ <;>
    · have hα : α = 36 := by omega
      have hβ : β = -3 := by omega
      subst hα hβ; decide

/-- tr S = 11, det S = −6: θ± are the roots of x² − 11x − 6
    (hence θ± = (11 ± √145)/2, since 11² + 24 = 145). -/
theorem theta_charpoly :
    (14 : Int) + (-3) = 11 ∧ (14 : Int) * (-3) - 36 * (-1) = -6 ∧
    (11 : Int) ^ 2 + 4 * 6 = 145 := by decide

/-- THE MENU COLLAPSE: 7a + 5c = 84 with a ≤ 20, c ≤ 5 forces (a,c) = (12,0).
This is the step that pins spec(D) = {3¹², (−4)⁸, (−3)⁵, θ₊, θ₋}. -/
theorem multiplicities_unique :
    ∀ a : Nat, a < 21 → ∀ c : Nat, c < 6 →
      7 * a + 5 * c = 84 → a = 12 ∧ c = 0 := by decide

/-- Trace closures at the forced spectrum: tr D² = 414 and tr D³ = 1206. -/
theorem trace_closures :
    (9 : Int) * 12 + 16 * 8 + 9 * 5 + 133 = 414 ∧
    (27 : Int) * 12 - 64 * 8 - 27 * 5 + 1529 = 1206 := by decide

/-- tr S⁴ = 133² − 2·36 = 17617 and tr D⁴ = 972 + 2048 + 405 + 17617 = 21042. -/
theorem trace_D4 :
    (133 : Int) ^ 2 - 2 * 36 = 17617 ∧
    (972 : Int) + 2048 + 405 + 17617 = 21042 := by decide

/-- Row sums: ΣD = 14·27 − 72 = 306; with the 2-entries contributing 108,
the graph A of 1-entries has exactly (306 − 108)/2 = 99 edges. -/
theorem edge_count :
    (14 : Int) * 27 - 72 = 306 ∧ (306 : Int) = 2 * 99 + 2 * 54 := by decide

/-- Parity law: weighted triangle count 201 with mixed triangles contributing
in pairs/quadruples/octuples forces the number of pure-1 triangles to be ODD. -/
theorem pure1_triangles_odd :
    ∀ tA x y z : Nat, tA + 2 * x + 4 * y + 8 * z = 201 → tA % 2 = 1 := by
  intro tA x y z h; omega

/-! ## §2  Cycle-type cage (Lemma 5) — general combinatorics -/

/-- Sum of a list bounds its length when every part is ≥ 3. -/
theorem three_le_sum (l : List Nat) (h : ∀ x ∈ l, 3 ≤ x) :
    3 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 3 ≤ a := h a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, 3 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have := ih ht
      simp [List.sum_cons, List.length_cons]; omega

/-- Cycle lengths sum to 27 with parts ≥ 3 ⟹ at most 9 cycles. -/
theorem cycle_count_le_nine (l : List Nat)
    (h3 : ∀ x ∈ l, 3 ≤ x) (h27 : l.sum = 27) : l.length ≤ 9 := by
  have := three_le_sum l h3; omega

/-- Parity: a list of naturals summing to an odd number has an odd number of
odd entries (the number of odd cycles is odd). -/
theorem odd_cycles_odd (l : List Nat) (h : l.sum % 2 = 1) :
    (l.filter (fun x => x % 2 == 1)).length % 2 = 1 := by
  have key : ∀ m : List Nat,
      m.sum % 2 = (m.filter (fun x => x % 2 == 1)).length % 2 := by
    intro m
    induction m with
    | nil => rfl
    | cons a t ih =>
        by_cases hp : a % 2 = 1
        · simp [List.sum_cons, hp, List.length_cons]; omega
        · simp [List.sum_cons, hp]; omega
  have := key l; omega

/-! ## §3  Entanglement Lemma and the r = 8 collapse — integer certificates -/

/-- The 2×2 minor law behind entanglement: for the compression 2×2 block with
diagonal a, c ≥ 4 and λ₂ ≤ 3, the paper derives x² ≥ (a−3)(c−3). Here: the
identity ((a+c) − 6)² − (a−c)² = 4(a−3)(c−3), in cleared product form. -/
theorem pair_minor_identity (a c : Int) :
    (a + c - 6) * (a + c - 6) - (a - c) * (a - c)
      = 4 * ((a - 3) * (c - 3)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
             Int.mul_comm c a]
  omega

/-- Trace bound kills r = 9:  9 > (5+√145)/2  ⟺  (2·9−5)² = 169 > 145. -/
theorem r9_dead : (2 * 9 - 5 : Int) ^ 2 = 169 ∧ (169 : Int) > 145 := by decide

/-- r = 8 fits under the cap: (2·8−5)² = 121 ≤ 145. -/
theorem r8_fits : (2 * 8 - 5 : Int) ^ 2 = 121 ∧ (121 : Int) ≤ 145 := by decide

/-- At r = 8, one chord in a 6-cycle fits (q = 8 + 1/3: (2q−5)² = (37/3)²... in
cleared form 35² = 1225 ≤ 145·9 = 1305), but any two chords do not
(minimum q = 8 + 2/3: 41² = 1681 > 1305). -/
theorem r8_chord_budget :
    (35 : Int) ^ 2 ≤ 145 * 9 ∧ (41 : Int) ^ 2 > 145 * 9 := by decide

/-- Ceiling pair minimums used in the collapse: ⌈√18⌉ = 5, ⌈√24⌉ = 5,
⌈√20⌉ = 5, ⌈√15⌉ = 4, ⌈√12⌉ = 4, ⌈√16⌉ = 4. -/
theorem pair_minimums :
    ((4:Nat)^2 < 18 ∧ (5:Nat)^2 ≥ 18) ∧ ((4:Nat)^2 < 24 ∧ (5:Nat)^2 ≥ 24) ∧
    ((4:Nat)^2 < 20 ∧ (5:Nat)^2 ≥ 20) ∧ ((3:Nat)^2 < 15 ∧ (4:Nat)^2 ≥ 15) ∧
    ((3:Nat)^2 < 12 ∧ (4:Nat)^2 ≥ 12) ∧ ((4:Nat)^2 ≥ 16 ∧ (3:Nat)^2 < 16) := by
  decide

/-- KILL of (3⁹): pair minimums alone need 36·3 = 108 > 99 edges. -/
theorem kill_3x9 : 36 * 3 = 108 ∧ 108 > 99 := by decide

/-- KILL of (4,4,4,3⁵): pair minimums need 3·4 + 15·4 + 10·3 = 102 > 99. -/
theorem kill_444_35 : 3 * 4 + 15 * 4 + 10 * 3 = 102 ∧ 102 > 99 := by decide

/-- 3×3 principal minor of E* (the triple-determinant law). -/
def det3 (p1 p2 p3 e12 e13 e23 : Int) : Int :=
  p1 * (p2 * p3 - e23 ^ 2) - e12 * (e12 * p3 - e23 * e13)
    + e13 * (e12 * e23 - p2 * e13)

/-- Slack-placement kills in the r = 8 collapse: every illegal bump has a
triple minor equal to −3; the unique legal bump (5,4)→6 has minor 0. -/
theorem bump_kills :
    det3 3 3 3 4 3 3 = -3 ∧      -- (3,3) pair bumped to 4, any third 3-cycle
    det3 6 3 3 6 5 3 = -3 ∧      -- (6,3) pair bumped to 6 in (6,3⁷)
    det3 5 3 3 5 4 3 = -3 ∧      -- (5,3) pair bumped to 5 in (5,4,3⁶)
    det3 4 3 3 5 4 3 = -3 ∧      -- (4,3) pair bumped to 5 in (5,4,3⁶)
    det3 5 4 3 6 4 4 = 0 := by   -- (5,4) pair bumped to 6: the survivor
  decide

/-- Survivor S₁ = (6,3⁷) + chord: budget exact and μ-accounting exact. -/
theorem S1_accounting :
    1 + 7 * 5 + 21 * 3 = 99 ∧ 23 + 7 * 7 = 72 ∧
    -- rank-2 certificate: the two shapes of 3×3 principal minors both vanish,
    -- and a 2×2 minor is negative (8·3 − 5² = −1):
    det3 8 3 3 5 5 3 = 0 ∧ det3 3 3 3 3 3 3 = 0 ∧ (8 : Int) * 3 - 5 ^ 2 = -1 := by
  decide

/-- Survivor S₂ = (5,4,3⁶): budget exact, μ-accounting exact, all four shapes
of 3×3 principal minors vanish, and a 2×2 minor is negative (5·4 − 36 = −16). -/
theorem S2_accounting :
    6 + 6 * 4 + 6 * 4 + 15 * 3 = 99 ∧ 20 + 10 + 6 * 7 = 72 ∧
    det3 5 4 3 6 4 4 = 0 ∧ det3 5 3 3 4 4 3 = 0 ∧
    det3 4 3 3 4 4 3 = 0 ∧ det3 3 3 3 3 3 3 = 0 ∧
    (5 : Int) * 4 - 6 ^ 2 = -16 := by decide

/-- λ₁(Q) ≤ θ₊ for S₁, in cleared integer form: the comparison
(25+√639)/6 ≤ (5+√145)/2 reduces to 60√145 ≤ 766, i.e. 3600·145 ≤ 766². -/
theorem S1_top_eig_fits : 3600 * 145 = 522000 ∧ (766 : Nat) ^ 2 = 586756 ∧
    522000 ≤ 586756 := by decide

/-- λ₁(Q) ≤ θ₊ for S₂: 4 + 4√(6/5) ≤ (5+√145)/2 reduces to
36·145·25 ≤ 386², i.e. 130500 ≤ 148996. -/
theorem S2_top_eig_fits : 36 * 145 * 25 = 130500 ∧ (386 : Nat) ^ 2 = 148996 ∧
    130500 ≤ 148996 := by decide

/-! ## §4  Even-cycle alternation (Lemma 7) — the chord-placement strike -/

/-- Alternating vector on the 6-cycle: distance-3 chord gives
zᵀDz = −24 − 2 < −4·6 (kills), distance-2 gives −24 + 2 ≥ −24 (survives). -/
theorem chord_placement :
    (-24 : Int) + 2 * (-1) < -4 * 6 ∧ (-24 : Int) + 2 * 1 ≥ -4 * 6 := by decide

/-! ## §5  Isoperimetric bound (Lemma 8) — instantiated per cycle length -/

/-- A 3-cycle emits ≥ 23 A-edges: from c² ≥ 3(24 + 2(99−c)), i.e.
c² + 6c ≥ 666, with 0 ≤ c ≤ 99 (emission is bounded by the edge total). -/
theorem three_cycle_emits_23 :
    ∀ c : Nat, c < 100 → c * c + 6 * c ≥ 666 → c ≥ 23 := by decide

/-- Hence every 3-cycle has m-weight μ = 30 − c ≤ 7. -/
theorem three_cycle_mu_le_7 :
    ∀ c μ : Nat, μ + c = 30 → c ≥ 23 → μ ≤ 7 := by intro c μ h1 h2; omega

/-- The survivors sit AT the boundary: 23² = 529 ≥ 528 = 3·(24 + 2·76),
with margin exactly one. -/
theorem boundary_margin_one :
    (23 : Nat) ^ 2 = 529 ∧ 3 * (24 + 2 * 76) = 528 ∧ 529 - 528 = 1 := by decide

/-- Emission floors for ℓ = 4, 5 (from (c+ℓ)² ≥ 225ℓ, c ≤ 99):
a 4-cycle emits ≥ 26, a 5-cycle emits ≥ 29. -/
theorem emission_floors :
    (∀ c : Nat, c < 100 → (c + 4) ^ 2 ≥ 225 * 4 → c ≥ 26) ∧
    (∀ c : Nat, c < 100 → (c + 5) ^ 2 ≥ 225 * 5 → c ≥ 29) := by decide

/-! ## §6  Hyperbolic collinearity of the survivors (Round 4 corollary) -/

/-- S₂'s cycle-points are exactly collinear: cosh(d₅₃+d₃₄) = cosh d₅₄ in
cleared form — (16+2)²·5 = 9·15·12 and 6²·5 = 9·20 (both sides equal 9/5
after normalisation). -/
theorem S2_collinear :
    (16 + 2 : Nat) ^ 2 * 5 = 9 * 15 * 12 ∧ (6 : Nat) ^ 2 * 5 = 9 * 20 := by
  decide

/-- Sanity for S₁'s two-point geometry: y₆₃² = 25/24 > 1 (cleared: 25 > 24),
y₃₃ = 1. -/
theorem S1_two_points : (25 : Nat) > 24 ∧ (3 : Nat) / 3 = 1 := by decide

end Flood
