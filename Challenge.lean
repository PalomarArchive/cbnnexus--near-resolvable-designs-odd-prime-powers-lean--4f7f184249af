module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity

/-!
# Simple near-resolvable designs at odd prime powers

The round indexed by a player omits that player. A block is a finite set,
so its size counts distinct players. Injectivity across the entire product
of rounds and positions forbids repetitions, including across rounds.
The pair condition counts the positions containing both players, for each
choice of distinct players.
-/

@[expose] public section

namespace NRB

open Finset
open scoped Classical

/-- A simple near-resolvable 2-(v,k,k-1) design with k blocks per round. -/
def ExistsDesign (v k : ℕ) : Prop :=
  ∃ (P T : Type) (_ : Fintype P) (_ : Fintype T),
    Fintype.card P = v ∧ Fintype.card T = k ∧
    ∃ blocks : P × T → Finset P,
      Function.Injective blocks ∧
      (∀ i, (blocks i).card = k) ∧
      (∀ r t, r ∉ blocks (r, t)) ∧
      (∀ r x, x ≠ r → ∃! t, x ∈ blocks (r, t)) ∧
      (∀ x y, x ≠ y →
        (univ.filter fun i => x ∈ blocks i ∧ y ∈ blocks i).card = k - 1)

/-- Existence for all odd prime powers. -/
theorem odd_prime_power (q : ℕ) (hp : IsPrimePow q) (ho : Odd q) :
    ExistsDesign (q ^ 2 + 1) q := by
  sorry

/-- In particular, a simple near-resolvable 2-(290,17,16) design. -/
theorem players290 : ExistsDesign 290 17 := by
  sorry

end NRB
