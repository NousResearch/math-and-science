import Lemmas.WindowFactorialBudget
open Real
namespace V7
set_option maxHeartbeats 800000 in
theorem winScalarZones {E l y : ℝ} {k P : ℕ} (hE : 0 < E) (he : log E ≤ -49/100*y) (hP : 0 < P) (hl : l = winL P) (hk : 0 < k) (hky : (k:ℝ)*y = l) (hy : 1000000 ≤ y) (hks : (k:ℝ) ≤ y/1000) : let R := exp (y/4); let T := (P:ℝ)^2; let a := exp (-10*(k:ℝ)-10); let d := 2*π*winDelta P; let C := (1+E)^k+1; 2*R*(k*E*(1+E)^k)+2*(C*4/d^2)/T ≤ 2*a ∧ (2*(4/(2*π*R)^2+E)^k)^2*(5*π/d) ≤ (P:ℝ)^(2/3:ℝ)*(2*winRad P)*a^2 := by
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hyl : y≤l := by nlinarith [mul_le_mul_of_nonneg_right hk1 (show 0≤y by linarith)]
  have hLP : log P = l+log 2 := by rw [hl,winL,log_div hP'.ne' (by norm_num)]; ring
  have hlogk := log_le_self hk'.le
  have hke : (k:ℝ)*E ≤ 1 := by
    apply (log_le_log_iff (mul_pos hk' hE) (by norm_num)).mp
    rw [log_mul hk'.ne' hE.ne',log_one]; linarith
  have hpow : (1+E)^k ≤ exp 1 := calc
    _ ≤ (exp E)^k := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp E]) _
    _ ≤ _ := by rw [←exp_nat_mul]; exact exp_le_exp.mpr hke
  have hpow0 : 0 < (1+E)^k := by positivity
  have hlogpow := (log_le_iff_le_exp hpow0).mpr hpow
  let A := exp (-10*(k:ℝ)-10)
  let R := exp (y/4)
  let d := 2*π*winDelta P
  have hR : 0<R := exp_pos _
  have hd : 0<d := by dsimp [d,winDelta]; positivity
  have hld : log d = log 2 + log π - log 100 - log P/2 := by
    dsimp [d,winDelta]; simp (disch := positivity) only [log_mul,log_div,log_one,log_sqrt]; ring
  have hlogC : log ((1+E)^k+1) ≤ 4 := (log_le_self (by positivity)).trans (by linarith [exp_one_lt_d9])
  have hlow : 2*R*(k*E*(1+E)^k) ≤ A := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hR.ne',log_mul (by positivity) hpow0.ne',log_mul hk'.ne' hE.ne']
    change log 2 + log (exp (y/4)) + (log (k:ℝ) + log E + log ((1+E)^k)) ≤ _
    rw [log_exp]; linarith [log_two_lt_d9]
  have htail : 2*(((1+E)^k+1)*4/d^2)/(P:ℝ)^2 ≤ A := by
    apply (log_le_iff_le_exp (by positivity)).mp
    simp (disch := positivity) only [log_div,log_mul,log_pow]
    rw [hld,hLP]; norm_num
    linarith [log_le_self (by norm_num : 0≤(100:ℝ)),log_le_self (by norm_num : 0≤(4:ℝ)),log_two_lt_d9,log_two_gt_d9,log_nonneg (by linarith [pi_gt_three] : 1≤π)]
  refine ⟨by linarith only [hlow,htail],?_⟩
  have hb : 4/(2*π*R)^2 ≤ exp (-49/100*y) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    simp (disch := positivity) only [log_div,log_pow,log_mul, R,log_exp]
    linarith [log_le_self (by norm_num : 0≤(4:ℝ)),log_two_gt_d9,log_nonneg (by linarith [pi_gt_three] : 1≤π)]
  have hbase0 : 0<4/(2*π*R)^2+E := by positivity
  have hbase : log (4/(2*π*R)^2+E) ≤ -48/100*y := by
    have H := log_le_log hbase0 (show 4/(2*π*R)^2+E ≤ 2*exp (-49/100*y) by linarith [(log_le_iff_le_exp hE).mp he])
    rw [log_mul (by norm_num) (by positivity),log_exp] at H
    linarith [log_two_lt_d9]
  have hmid := mul_le_mul_of_nonneg_left hbase hk'.le
  have hA : 0<A := exp_pos _
  have rhs : log ((P:ℝ)^(2/3:ℝ)*(2*winRad P)*A^2) = 2/3*log P + (log 2-log 20-log P) + 2*(-10*(k:ℝ)-10) := by
    unfold winRad
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_rpow,log_one,A,log_exp]
    ring
  change (2*(4/(2*π*R)^2+E)^k)^2*(5*π/d) ≤ (P:ℝ)^(2/3:ℝ)*(2*winRad P)*A^2
  apply (log_le_log_iff (by positivity) (by dsimp [winRad,A]; positivity)).mp
  rw [rhs,log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity),log_pow,log_div (by positivity) hd.ne',log_mul (by norm_num) pi_pos.ne',hld,hLP]
  norm_num
  nlinarith only [hmid,hky,hks,hyl,hy,log_two_lt_d9,log_two_gt_d9,log_le_self (by norm_num : 0≤(100:ℝ)),log_le_self (by norm_num : 0≤(5:ℝ)),log_le_self (by norm_num : 0≤(20:ℝ))]
end V7
