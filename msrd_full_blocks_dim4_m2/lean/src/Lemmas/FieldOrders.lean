import Mathlib
theorem srNotSix (F : Type) [Field F] [Fintype F] : Fintype.card F ≠ 6 := by
  intro h
  have hp := FiniteField.isPrimePow_card F
  rw [h] at hp
  exact (by decide : ¬ IsPrimePow (6 : ℕ)) hp
