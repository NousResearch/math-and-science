import Mathlib
open Finset Complex
namespace V7
theorem lCenterLower (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s.re = 2) : 1/4 ≤ ‖χ.LFunction s‖ := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  have H : HasSum (LSeries.term (fun n : ℕ => χ (n : ZMod q)) s) (χ.LFunction s) := by
    rw [χ.LFunction_eq_LSeries h1]; exact (χ.LSeriesSummable_of_one_lt_re h1).hasSum
  have h := (H.sub (hasSum_ite_eq (1 : ℕ) (1 : ℂ))).norm_le_of_bounded (hasSum_zeta_two.sub (hasSum_ite_eq (1 : ℕ) (1 : ℝ))) (by
    intro n
    by_cases h : n = 1
    · subst n; simp [LSeries.term]
    · simp only [ite_eq_right h, sub_zero, LSeries.norm_term_eq, hs]
      by_cases hn : n = 0
      · subst n; norm_num
      · rw [ite_eq_right hn, Real.rpow_two]; gcongr; exact χ.norm_le_one _)
  have t := norm_sub_norm_le (1:ℂ) (χ.LFunction s)
  rw [norm_one, norm_sub_rev] at t
  nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0 < 3.15 + Real.pi by linarith [Real.pi_pos])]
end V7
