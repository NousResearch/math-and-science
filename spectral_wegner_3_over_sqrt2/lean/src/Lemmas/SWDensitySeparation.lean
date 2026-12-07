import Lemmas.SWBase
theorem swDensitySeparation {T m h d : ℕ} (hm : 1 ≤ m ∧ m ≤ T) (hh : 1 ≤ h ∧ h ≤ T) (hp : m+h+1+(if 2 ≤ min m h then 1 else 0) ≤ d) (β : ℝ) (hb : (T:ℝ)+1 ≤ β*(2*T+4)) : (m:ℝ)+h ≤ 2*β*d := by
  have hden : 0 < 2*(T:ℝ)+4 := by positivity
  apply (mul_le_mul_iff_left₀ hden).mp
  have hmul := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2*d by positivity)
  by_cases hs : 2 ≤ min m h
  · simp only [ite_eq_left hs] at hp
    have hD : (m:ℝ)+h+2 ≤ d := by exact_mod_cast (show m+h+2 ≤ d by omega)
    have hS : (m:ℝ)+h ≤ 2*T := by exact_mod_cast (show m+h ≤ 2*T by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show (0:ℝ) ≤ (T:ℝ)+1 by positivity)]
  · simp only [ite_eq_right hs, Nat.add_zero] at hp
    have hD : (m:ℝ)+h+1 ≤ d := by exact_mod_cast hp
    have hS : (m:ℝ)+h ≤ T+1 := by exact_mod_cast (show m+h ≤ T+1 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show (0:ℝ) ≤ (T:ℝ)+1 by positivity)]
