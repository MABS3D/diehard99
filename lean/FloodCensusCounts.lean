/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodCensusCounts.lean — Rounds 10g–10i concrete counts (f = 1
involution campaign), kernel decide throughout (never native_decide).

Axiomatization convention (as in FloodPrism.lean): the finite objects
of the paper are encoded as explicit ℕ-pair edge lists and row-list
matrices; every count below is a closed computation certified by
`decide +kernel`, so the kernel itself replays the enumeration.

What is certified, against flood-spectrum.tex:

  * A₃ supply counts (thm:k23census, thm:c6dead corrected, and the
    mass test of Round 10g).  A 3-matching of K₇ is a triple of
    pairwise-disjoint edges; the counts below certify the paper's
    inclusion–exclusion values:
      total_A3 : K₇ itself has 105 three-matchings (sanity anchor);
      k23_A3   : avoiding H = K₂,₃ (parts {0,1}/{2,3,4}) leaves
                 105 − 6·15 + 6·3 = 33  — the exact tie 33 = 33 that
                 forces FULL alignment in thm:k23census;
      c6_A3    : avoiding H = C₆ leaves 105 − 6·15 + 9·3 − 2 = 40 —
                 the supply 2·A₃ = 80 of the corrected C₆ ledger.
  * Attachment connectivity (thm:k23dead; C₆ coherence clause of
    Round 10i).  The disjointness graph induced on a cross vertex's
    attached fibres is CONNECTED — the hypothesis that makes the
    attachment index constant per cross vertex.  Certified via
    entrywise positivity of (I + A)^(n−1) over ℕ:
      k23_attachment_connected : 8 fibres [Bu,Bv,yz,yu,yv,zu,zv,uv],
        9 disjointness edges, (I + A)⁷ entrywise positive;
      c6_attachment_connected  : 7 fibres [35,36,46,3w,4w,5w,6w],
        7 disjointness edges, (I + A)⁶ entrywise positive.

Matrices are lists of rows so that each power is forced ONCE as literal
data during kernel reduction (no re-evaluation blow-up); positivity of
(I + A)^t i j for all i, j < n is exactly connectivity with diameter
≤ t.  Kernel-verified; no sorry; standard axioms only (decide +kernel
adds none).
-/

import Mathlib

namespace FloodCensusCounts

/- ================================================================
   A₃ counts: 3-matchings of K₇ avoiding a forbidden shape H
   ================================================================ -/

/-- The 21 edges of K₇ on vertices 0..6, normalised i < j. -/
def edges7 : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
   (1,2),(1,3),(1,4),(1,5),(1,6),
   (2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),
   (4,5),(4,6),
   (5,6)]

/-- H = K₂,₃ with parts {0,1} and {2,3,4} (the k = 6 K₂,₃ shape). -/
def k23H : List (ℕ × ℕ) := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]

/-- H = C₆ on vertices 0..5 (the k = 6 C₆ shape; vertex 6 free). -/
def c6H : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]

/-- Two K₇ edges are disjoint (all four endpoints distinct). -/
def disj (e f : ℕ × ℕ) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

/-- Completions of the fixed edge `e`: pairs (f before g in the list)
with e, f, g pairwise disjoint. -/
def count2 (e : ℕ × ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | f :: rest =>
      (if disj e f then rest.countP (fun g => disj e g && disj f g) else 0)
        + count2 e rest

/-- Number of 3-matchings (unordered pairwise-disjoint triples), each
counted once by list position of its first edge. -/
def count3 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: rest => count2 e rest + count3 rest

/-- The edges of K₇ avoiding the forbidden shape H. -/
def avoiding (H : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  edges7.filter (fun e => !(H.contains e))

/-- Both k = 6 shapes remove six edges: 15 remain. -/
theorem avoiding_sizes :
    (avoiding k23H).length = 15 ∧ (avoiding c6H).length = 15 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- Sanity anchor (H = ∅): K₇ has exactly 105 three-matchings. -/
theorem total_A3 : count3 edges7 = 105 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- A₃(K₂,₃) = 33: certifies 105 − 6·15 + 6·3 of thm:k23census — the
exact coincidence with the required α = 33 forcing full alignment. -/
theorem k23_A3 : count3 (avoiding k23H) = 33 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- A₃(C₆) = 40: certifies 105 − 6·15 + 9·3 − 2 of the corrected C₆
ledger (supply 2·A₃ = 80 against demand N_aaa = 84 − 2κ). -/
theorem c6_A3 : count3 (avoiding c6H) = 40 := by
  decide +kernel

/- ================================================================
   Attachment fibre graphs: connectivity via (I + A)^t ≫ 0
   ================================================================ -/

/-- Dot product of two rows. -/
def dotL : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

/-- Column j of a row-list matrix. -/
def colL (m : List (List ℕ)) (j : ℕ) : List ℕ :=
  m.map (fun r => r.getD j 0)

/-- Product of n × n row-list matrices. -/
def mulM (n : ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  a.map (fun r => (List.range n).map (fun j => dotL r (colL b j)))

/-- The n × n identity matrix. -/
def idM (n : ℕ) : List (List ℕ) :=
  (List.range n).map (fun i => (List.range n).map
    (fun j => if i = j then 1 else 0))

/-- I + A for the symmetrised adjacency of an edge list. -/
def onePlusA (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    (if i = j then 1 else 0)
      + (if es.contains (i, j) || es.contains (j, i) then 1 else 0)))

/-- t-th matrix power; the recursive call occurs once, so each power is
forced to literal data exactly once under kernel reduction. -/
def powM (n : ℕ) (b : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => idM n
  | t + 1 => mulM n (powM n b t) b

/-- Entry (i, j) of a row-list matrix. -/
def entryM (m : List (List ℕ)) (i j : ℕ) : ℕ :=
  (m.getD i []).getD j 0

/-- Disjointness graph of a K₂,₃ cross vertex's 8 attached fibres,
vertices [Bu,Bv,yz,yu,yv,zu,zv,uv] = 0..7 (thm:k23dead). -/
def k23Attach : List (ℕ × ℕ) :=
  [(0,2),(0,4),(0,6),(1,2),(1,3),(1,5),(2,7),(3,6),(4,5)]

/-- Disjointness graph of a C₆ cross vertex's 7 attached fibres,
vertices [35,36,46,3w,4w,5w,6w] = 0..6 (Round 10i coherence clause). -/
def c6Attach : List (ℕ × ℕ) :=
  [(0,2),(0,4),(0,6),(1,4),(1,5),(2,3),(2,5)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The K₂,₃ attachment graph is CONNECTED: (I + A)⁷ is entrywise
positive.  This is the hypothesis making the attachment index c(n)
constant per cross vertex in the copy-colouring kill. -/
theorem k23_attachment_connected :
    ∀ i < 8, ∀ j < 8,
      0 < entryM (powM 8 (onePlusA 8 k23Attach) 7) i j := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
/-- The C₆ attachment graph is CONNECTED: (I + A)⁶ is entrywise
positive (the per-vertex coherence premise of the corrected C₆
ledger's maximal-N_aax clause). -/
theorem c6_attachment_connected :
    ∀ i < 7, ∀ j < 7,
      0 < entryM (powM 7 (onePlusA 7 c6Attach) 6) i j := by
  decide +kernel

end FloodCensusCounts

#print axioms FloodCensusCounts.avoiding_sizes
#print axioms FloodCensusCounts.total_A3
#print axioms FloodCensusCounts.k23_A3
#print axioms FloodCensusCounts.c6_A3
#print axioms FloodCensusCounts.k23_attachment_connected
#print axioms FloodCensusCounts.c6_attachment_connected
