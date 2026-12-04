import Lemmas.LStripLogDeriv
open Complex MeasureTheory
namespace V7
noncomputable def tentK (z : ℂ) : ℂ := if z=0 then 1 else (cexp z + cexp (-z)-2)/z^2
theorem tentKDecay (z : ℂ) (h1 : -1 ≤ z.re) (h2 : z.re ≤ -1/4) : ‖tentK z‖ ≤ 256/(1+|z.im|)^2 := by
  have hn : z ≠ 0 := by intro e; simp [e] at h2; norm_num at h2
  rw [tentK, ite_eq_right hn, norm_div, norm_pow]
  have he1 : ‖cexp z‖ ≤ 3 := by rw [norm_exp]; exact (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_three.le
  have he2 : ‖cexp (-z)‖ ≤ 3 := by rw [norm_exp,neg_re]; exact (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_three.le
  have hnum : ‖cexp z + cexp (-z) -2‖ ≤ 8 := by have H := norm_sub_le (cexp z + cexp (-z)) (2:ℂ); rw [Complex.norm_two] at H; linarith [norm_add_le (cexp z) (cexp (-z))]
  have hden : (1+|z.im|)^2 ≤ 32*‖z‖^2 := by
    have H := Complex.sq_norm_sub_sq_re z
    have h := mul_nonneg (show 0 ≤ -z.re-1/4 by linarith) (show 0 ≤ -z.re+1/4 by linarith)
    nlinarith [sq_abs z.im, sq_nonneg (|z.im|-1), sq_nonneg z.im]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg (1+|z.im|))]
theorem tentLogWeight (q : ℕ) [NeZero q] (t v : ℝ) : Real.log (q*(3+|v|)) / (1+|v-t|)^2 ≤ (3*Real.log (q*(3+|t|))) * (1+|v-t|)^(-(3/2):ℝ) := by
  let X := 1+|v-t|
  let T : ℝ := q*(3+|t|)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hT : 3 ≤ T := by dsimp [T]; nlinarith [abs_nonneg t,mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (abs_nonneg t)]
  have hX : 1 ≤ X := by simp [X]
  have hp : 0 < X := by linarith
  have hl : 1 ≤ Real.log T := by rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos _); linarith [Real.exp_one_lt_three]
  have hx := Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/2)
  have hv : |v| ≤ |t|+|v-t| := by simpa [add_comm,sub_add_cancel] using abs_add_le (v-t) t
  have h1 : Real.log (q*(3+|v|)) ≤ Real.log T + Real.log X := by
    rw [← Real.log_mul (by linarith : T≠0) hp.ne']; apply Real.log_le_log (by positivity)
    dsimp [T,X]; rw [mul_assoc]; gcongr; nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (v-t)),abs_nonneg (v-t)]
  change _ / X^2 ≤ 3*Real.log T * X^(-(3/2):ℝ)
  rw [div_le_iff₀ (by positivity)]; rw [mul_assoc, ← Real.rpow_natCast X 2, ← Real.rpow_add hp]; norm_num
  have hx' := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
end V7
