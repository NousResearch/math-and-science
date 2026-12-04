import Lemmas.WindowParameterGeometry
open Real Filter Topology
namespace V7
-- Scalar factor controlling the competing ordered factorizations: factorial * per-prime logs.
theorem winFactBudget : ∀ᶠ l : ℝ in atTop, let k := winN l; let y := l / k; (k.factorial:ℝ)*(log (exp 1*exp y+1))^k ≤ exp ((6/5)*winS l) := by
  filter_upwards [windowParameterGeometry, eventually_ge_atTop (4:ℝ), tendsto_log_atTop.eventually_ge_atTop 100] with l hg hl hlog
  obtain ⟨hs,hk,hlk,hkl,hy1,hy2,hbudget⟩ := hg
  let k := winN l
  let y := l/(k:ℝ)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hl' : 0<l := by linarith
  have hy : 0≤y := div_nonneg hl'.le hk'.le
  have Ssmall : winS l ≤ l := by dsimp [winS]; apply sqrt_le_iff.mpr ⟨hl'.le,?_⟩; nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hl') hl'.le]
  have ksmall : (k:ℝ) ≤ l := by by_contra! h; have H := mul_le_mul_of_nonneg_left hlog hk'.le; change (k:ℝ)*log l ≤ _ at hbudget; linarith
  have he1 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have ey : 1 ≤ exp y := one_le_exp hy
  have hb : log (exp 1*exp y+1) ≤ y+2 := by
    rw [←log_exp (y+2)]; apply log_le_log (by positivity)
    rw [show y+2 = 1+y+1 by ring,exp_add,exp_add]; nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ exp 1*exp y by nlinarith)) (sub_nonneg.mpr he1)]
  have B0 : 0 ≤ log (exp 1*exp y+1) := log_nonneg (by linarith [mul_pos (exp_pos 1) (exp_pos y)])
  have e : (k:ℝ)*y = l := by dsimp [y];field_simp
  have hb' : (k:ℝ)*log (exp 1*exp y+1) ≤ 3*l := by nlinarith [mul_le_mul_of_nonneg_left hb hk'.le]
  have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hlog3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h3 : (k:ℝ)*log (3*l) ≤ 6/5*winS l := by
    rw [log_mul (by norm_num) hl'.ne']; change (k:ℝ)*log l ≤ 11/10*winS l at hbudget
    have H := mul_le_mul_of_nonneg_left hlog hk'.le
    nlinarith [mul_le_mul_of_nonneg_left hlog3 hk'.le]
  calc
    _ ≤ (k:ℝ)^k*(log (exp 1*exp y+1))^k := mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ (3*l)^k := by rw [←mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hk'.le B0) hb' _
    _ = exp ((k:ℝ)*log (3*l)) := by rw [exp_nat_mul,exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr h3
end V7
