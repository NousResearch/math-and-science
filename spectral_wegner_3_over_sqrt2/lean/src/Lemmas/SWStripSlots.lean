import Lemmas.SWBase
private def wiggle (t : ℕ) : ℤ := if t%2=1 then (t/2:ℕ) else -((t/2:ℕ) : ℤ)
theorem swStripSlots (c : ℝ) : ∃ z : ℕ → ℤ, (∀ t : ℕ, 0 < t → c - (t:ℝ)/2 ≤ z t ∧ (z t : ℝ) < c + (t:ℝ)/2) ∧ (∀ t s : ℕ, 0<t → 0<s → z t = z s → t=s) := by
  let b := ⌈c - 1/2⌉
  have hb₁ : c - 1/2 ≤ (b:ℝ) := Int.le_ceil _
  have hb₂ : (b:ℝ) < c + 1/2 := by have := Int.ceil_lt_add_one (c-1/2); dsimp [b]; linarith
  refine ⟨fun t => if c ≤ (b:ℝ) then b + wiggle t else b - wiggle t, ?_, ?_⟩
  · intro t ht
    by_cases hw : t%2=1
    · have he : (t:ℝ) = 2*((t/2:ℕ):ℝ) + 1 := by exact_mod_cast (show t=2*(t/2)+1 by omega)
      simp only [wiggle, ite_eq_left hw]
      split <;> simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t/2)]
    · have he : (t:ℝ) = 2*((t/2:ℕ):ℝ) := by exact_mod_cast (show t=2*(t/2) by omega)
      have hn : (1:ℝ) ≤ ((t/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ t/2 by omega)
      simp only [wiggle, ite_eq_right hw]
      split <;> simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_natCast] <;> constructor <;> linarith
  · intro t s ht hs eq
    have hw : wiggle t = wiggle s := by by_cases h : c ≤ (b:ℝ) <;> simp [h] at eq <;> omega
    simp only [wiggle] at hw
    split at hw <;> split at hw <;> omega
