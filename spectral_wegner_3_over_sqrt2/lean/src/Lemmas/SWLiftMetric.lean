import Lemmas.SWBase
theorem swLiftMetric (N : ℕ) (i j : Fin N) : (∀ w : ℤ, (swCirc N i.val j.val : ℤ) ≤ |(i.val:ℤ)-j.val + w*N|) ∧ ∃ w : ℤ, |(i.val:ℤ)-j.val+w*N| = (swCirc N i.val j.val:ℤ) := by
  have hi := i.isLt
  have hj := j.isLt
  have hN : (0:ℤ) ≤ N := by positivity
  have hab : |(i.val:ℤ)-j.val| = (i.val-j.val+(j.val-i.val) : ℕ) := by rcases le_total (i.val:ℤ) (j.val:ℤ) with hh|hh <;> first | rw [abs_of_nonpos (by omega)]; omega | rw [abs_of_nonneg (by omega)]; omega
  unfold swCirc
  constructor
  · intro w
    by_cases h : w = 0
    · subst w; simp only [zero_mul,add_zero,hab]; omega
    · by_cases hw : 1 ≤ w
      · have hb := mul_le_mul_of_nonneg_right hw hN
        simp only [one_mul] at hb
        rw [abs_of_nonneg (by omega)]
        omega
      · have hb := mul_le_mul_of_nonneg_right (show w ≤ -1 by omega) hN
        simp only [neg_one_mul] at hb
        rw [abs_of_nonpos (by omega)]
        omega
  · by_cases h : i.val-j.val+(j.val-i.val) ≤ N-(i.val-j.val+(j.val-i.val))
    · refine ⟨0, ?_⟩; simp only [zero_mul,add_zero, min_eq_left h, hab]
    · rw [min_eq_right (by omega)]
      by_cases hij : i.val ≤ j.val
      · refine ⟨1, ?_⟩; simp only [one_mul]; rw [abs_of_nonneg (by omega)]; omega
      · refine ⟨-1, ?_⟩; simp only [neg_one_mul]; rw [abs_of_nonpos (by omega)]; omega
