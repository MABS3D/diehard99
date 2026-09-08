/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

import FloodCyclicGraph
import FloodQuotientProjectors

/-!
Spectral multiplicities of the real cyclic quotient, derived from an actual
strongly regular graph. The trace is an explicit input: the classification of
diagonal orbit types is not assumed to have been formalized here.
-/

namespace FloodGraphProjectors

open FloodCyclicGraph FloodQuotientProjectors

variable {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph (I × ZMod 3)) [DecidableRel G.Adj]

theorem ranks_t27 (h : G.IsSRGWith 99 14 1 2)
    (hs : TranslationInvariant G) (htrace : (realQuotient G).trace = 54) :
    (P3 (realQuotient G)).rank = 24 ∧ (Pm4 (realQuotient G)).rank = 8 := by
  exact FloodQuotientProjectors.ranks_t27 (realQuotient G)
    (orbit_count G h) (real_quotient_isSymm G hs)
    (real_quotient_row_sum G h) (real_quotient_equation G h hs) htrace

theorem ranks_t6 (h : G.IsSRGWith 99 14 1 2)
    (hs : TranslationInvariant G) (htrace : (realQuotient G).trace = 12) :
    (P3 (realQuotient G)).rank = 18 ∧ (Pm4 (realQuotient G)).rank = 14 := by
  exact FloodQuotientProjectors.ranks_t6 (realQuotient G)
    (orbit_count G h) (real_quotient_isSymm G hs)
    (real_quotient_row_sum G h) (real_quotient_equation G h hs) htrace

end FloodGraphProjectors
