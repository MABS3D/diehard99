/-
Progetto Diehard99 — Andrea Marchello.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea Marchello
e consultare CITATION.cff.
-/

/-
FloodCompositionGroup.lean — the ABSTRACT-GROUP LAYER of the
composition argument (agent-reports/composition.md §§3, 7): the Cauchy
reduction and Theorem B, mathlib formalization.

  L1 (prime_divisors): if every prime-order element of a finite group
     G has order 2 or 3, then every prime dividing |G| is 2 or 3.
  L2 (two_group): adding "no element of order 3", every prime divisor
     is 2.
  THEOREM B (aut_trivial): adding "no element of order 2", |G| = 1 —
     the final composition: with the campaign's (H2) and (H4) closed
     and Behbahani–Lam's (H1), Aut(Γ) is trivial.

The hypotheses (H1), (H2), (H4) enter as named hypotheses, mirroring
the corpus convention.  The center-argument Theorem 5.5 (|H| ≤ 2 for
2-subgroups under the massacre) is queued separately.  No sorry,
standard axioms only.
-/

import Mathlib

namespace FloodCompositionGroup

variable {G : Type*} [Group G] [Fintype G]

/-- L1: under (H1) — every prime-order element has order 2 or 3 —
    every prime dividing |G| is 2 or 3 (Cauchy converts divisors into
    element orders; the single place (H1) enters the campaign). -/
theorem prime_divisors
    (h1 : ∀ g : G, (orderOf g).Prime → orderOf g = 2 ∨ orderOf g = 3)
    (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Fintype.card G) :
    p = 2 ∨ p = 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  have := h1 g (hg ▸ hp)
  omega

/-- L2: adding (H2) — no element of order 3 — every prime divisor
    of |G| is 2: G is a 2-group. -/
theorem two_group
    (h1 : ∀ g : G, (orderOf g).Prime → orderOf g = 2 ∨ orderOf g = 3)
    (h2 : ∀ g : G, orderOf g ≠ 3)
    (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Fintype.card G) :
    p = 2 := by
  rcases prime_divisors h1 p hp hdvd with h | h
  · exact h
  · haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
    exact absurd (hg.trans h) (h2 g)

/-- THEOREM B (final composition): with (H1) primes-of-elements ⊆
    {2,3}, (H2) no order 3, (H4) no order 2 — the group is trivial.
    If the Conway 99-graph exists and both campaign fronts close, it
    is asymmetric. -/
theorem aut_trivial
    (h1 : ∀ g : G, (orderOf g).Prime → orderOf g = 2 ∨ orderOf g = 3)
    (h2 : ∀ g : G, orderOf g ≠ 3)
    (h4 : ∀ g : G, orderOf g ≠ 2) :
    Fintype.card G = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := (Fintype.card G).exists_prime_and_dvd hne
  rcases prime_divisors h1 p hp hdvd with h | h <;>
    · haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
      subst h
      first
        | exact h4 g hg
        | exact h2 g hg

end FloodCompositionGroup
