import Mathlib

open Polynomial

theorem sb_cheb_radical (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : let z := t + Real.sqrt (t^2-1); (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t = (z^n + (z⁻¹)^n)/2 := by
  let r := Real.sqrt (t^2-1)
  let z := t+r
  let w := t-r
  have hr : r^2 = t^2-1 := Real.sq_sqrt (by nlinarith [sq_nonneg (t-1)])
  have hi : z⁻¹ = w := inv_eq_of_mul_eq_one_right (by dsimp [z,w]; nlinarith only [hr])
  have hz : z^2 = 2*t*z-1 := by dsimp [z]; nlinarith only [hr]
  have hw : w^2 = 2*t*w-1 := by dsimp [w]; nlinarith only [hr]
  change (Chebyshev.T ℝ (n : ℤ)).eval t = (z^n + (z⁻¹)^n)/2
  rw [hi]
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp [z,w]
  | more n h₀ h₁ =>
    push_cast at h₁ ⊢
    rw [Chebyshev.T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, h₀, h₁, pow_add, pow_one, hz, hw]
    ring
