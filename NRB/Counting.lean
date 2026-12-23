module

public import NRB.Design
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-! If every row is bounded by the average, every row attains the average. -/
@[expose] public section
namespace NRB

open Finset
open scoped Classical

variable {P T : Type} [Fintype P] [Fintype T]

theorem exactCounts {A U : Type} (s : Finset A) (t : Finset U) (R : A → U → Prop) [∀ a u, Decidable (R a u)]
    (k : ℕ) (bound : ∀ a ∈ s, (t.filter (R a)).card ≤ k)
    (total : ∑ u ∈ t, (s.filter fun a => R a u).card = s.card * k) :
    ∀ a ∈ s, (t.filter (R a)).card = k := by
  apply (sum_eq_sum_iff_of_le (g := fun _ => k) bound).mp
  simp only [card_filter] at total ⊢
  rw [sum_comm, total]
  simp

/-- Every position is full by counting incidences in its round.
Then for each fixed player count meetings, one partner at a time. -/
theorem fill {k : ℕ} (hp : Fintype.card P = k ^ 2 + 1) (ht : Fintype.card T = k)
    (b : P × T → Finset P) (bye : ∀ r t, r ∉ b (r,t))
    (unique : ∀ r x, x ≠ r → ∃! t, x ∈ b (r,t))
    (size : ∀ i, (b i).card ≤ k)
    (pairs : ∀ x y, x ≠ y →
      (univ.filter fun i => x ∈ b i ∧ y ∈ b i).card ≤ k - 1) :
    (∀ i, (b i).card = k) ∧
    (∀ x y, x ≠ y → (univ.filter fun i => x ∈ b i ∧ y ∈ b i).card = k - 1) := by
  classical
  have count (r x : P) (h : x ≠ r) :
      (univ.filter fun t => x ∈ b (r,t)).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa using unique r x h
  have full (i : P × T) : (b i).card = k := by
    obtain ⟨r,t⟩ := i
    have hf (a : T) : ((univ.erase r).filter fun x => x ∈ b (r,a)) = b (r,a) := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_right_iff_imp]
      exact fun h e => bye r a (e ▸ h)
    have h := exactCounts (univ : Finset T) (univ.erase r) (fun a x => x ∈ b (r,a)) k
      (by intro a _; rw [hf]; apply size)
      (by
        rw [sum_congr rfl (g := fun _ => 1) (fun x hx => count r x (mem_erase.mp hx).1)]
        simp [hp, ht, sq])
    simpa only [hf] using h t (mem_univ t)
  refine ⟨full, ?_⟩
  intro x y hxy
  have occ : (univ.filter fun i => x ∈ b i).card = Fintype.card P - 1 := by
    rw [card_filter, Fintype.sum_prod_type]
    have one (r : P) : (∑ a : T, if x ∈ b (r,a) then 1 else 0) = if r = x then (0:ℕ) else 1 := by
      split
      · subst r; simp [bye]
      · rw [← card_filter]; exact count _ _ (Ne.symm ‹_›)
    rw [sum_congr rfl (fun r _ => one r)]
    simp only [← ite_not (x := (1 : ℕ)) (y := 0)]
    rw [← card_filter]
    change (univ.filter fun r => r ≠ x).card = _
    rw [filter_ne']
    simp
  have row (i : P × T) : ((univ.erase x).filter fun a => x ∈ b i ∧ a ∈ b i).card =
      if x ∈ b i then k - 1 else 0 := by
    split
    next h =>
      have : ((univ.erase x).filter fun a => x ∈ b i ∧ a ∈ b i) = (b i).erase x := by
        ext; simp [h]
      rw [this, card_erase_of_mem h, full]
    next h => simp [h]
  exact exactCounts (univ.erase x) univ (fun a i => x ∈ b i ∧ a ∈ b i) (k-1)
    (fun a ha => pairs x a (mem_erase.mp ha).1.symm)
    (by
      simp_rw [row]
      rw [← sum_filter, sum_const, smul_eq_mul, occ, card_erase_of_mem (mem_univ _), card_univ])
    y (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩)

end NRB
