import Mathlib

theorem F4InstantonComplex.seven_point_identity (p : Polynomial ℝ) (hd : p.natDegree ≤ 6) (hz : ∀ i : Fin 7, p.eval (i.val : ℝ) = 0) : p = 0 := by
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun i : Fin 7 => (i.val : ℝ)) _ hz
  · simpa using Nat.lt_succ_of_le hd
  · exact Nat.cast_injective.comp Fin.val_injective
