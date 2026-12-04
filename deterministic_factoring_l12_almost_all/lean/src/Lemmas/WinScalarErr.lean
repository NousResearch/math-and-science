import Lemmas.WindowFactorialBudget
open Real
namespace V7
theorem winScErr {K l y : ℝ} {k P : ℕ} (hK : 0 < K) (hP : 0 < P) (hl : l = winL P) (hk : 0 < k) (hky : (k:ℝ)*y = l) (hy : 1000000 ≤ y) (hKl : log K ≤ y/10000) (hll : log l ≤ y/10000) : let E := K*(sqrt (exp y))⁻¹*(log (exp y))^2*log (3+2*π*(P:ℝ)^2); 0 < E ∧ log E ≤ -49/100*y := by
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hP1 : (1:ℝ)≤P := by exact_mod_cast hP
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hy' : 0<y := by linarith
  have hyl : y≤l := by nlinarith [mul_le_mul_of_nonneg_right hk1 hy'.le]
  have hl' : 0<l := by linarith
  have hLP : log P = l+log 2 := by rw [hl,winL,log_div hP'.ne' (by norm_num)]; ring
  have hZ : 1 < 3+2*π*(P:ℝ)^2 := by nlinarith [mul_pos pi_pos (sq_pos_of_pos hP')]
  have hZ' := log_pos hZ
  have hZL : log (3+2*π*(P:ℝ)^2) ≤ 10*l := by
    have H := log_le_log (by linarith : 0<3+2*π*(P:ℝ)^2) (show 3+2*π*(P:ℝ)^2 ≤ 11*(P:ℝ)^2 by nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (P:ℝ)),sq_nonneg ((P:ℝ)-1)])
    rw [log_mul (by norm_num) (by positivity),log_pow,hLP] at H
    norm_num at H
    linarith [log_le_self (by norm_num : 0≤(11:ℝ)),log_two_lt_d9]
  have hlogZ := log_le_log hZ' hZL
  rw [log_mul (by norm_num) hl'.ne'] at hlogZ
  simp only [log_exp]
  have hp0 : 0 < K*(sqrt (exp y))⁻¹*y^2*log (3+2*π*(P:ℝ)^2) := by positivity
  refine ⟨hp0,?_⟩
  simp (disch := positivity) only [log_mul,log_inv,log_sqrt,log_exp,log_pow]
  linarith [log_le_log hy' hyl,log_le_self (by norm_num : 0≤(10:ℝ))]
end V7
