module
public import NRB.Normals

@[expose] public section
namespace NRB
open Tower

/-- The quadratic tower exists over every finite field of odd order. -/
theorem over_field (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F)) :
    ExistsDesign (Fintype.card F ^ 2 + 1) (Fintype.card F) := by
  have h : ringChar F ≠ 2 := by
    rw [Ne,FiniteField.even_card_iff_char_two,Nat.odd_iff.mp ho]
    decide
  have : NeZero (2:F) := ⟨Ring.two_ne_zero h⟩
  obtain ⟨δ,hδ⟩ := FiniteField.exists_nonsquare h
  have : Fact (¬IsSquare δ) := ⟨hδ⟩
  obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare (ext_odd (δ := δ) ho)
  have : Fact (¬IsSquare D) := ⟨hD⟩
  obtain ⟨r,hr⟩ := roots ho D
  apply (scheme ho hr).design
  have big : 1 < Fintype.card F := Fintype.one_lt_card
  rw [Nat.odd_iff] at ho
  omega

/-- Existence for all odd prime powers. -/
theorem odd_prime_power (q : ℕ) (hp : IsPrimePow q) (ho : Odd q) :
    ExistsDesign (q ^ 2 + 1) q := by
  obtain ⟨p,e,hpr,he,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  have : Fact (Nat.Prime p) := ⟨hpr⟩
  let : Fintype (GaloisField p e) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he.ne']
  rw [← card] at ho ⊢
  exact over_field _ ho

/-- In particular, a simple near-resolvable 2-(290,17,16) design. -/
theorem players290 : ExistsDesign 290 17 := by
  exact odd_prime_power 17 (Nat.Prime.isPrimePow (by decide)) (by decide)

end NRB
