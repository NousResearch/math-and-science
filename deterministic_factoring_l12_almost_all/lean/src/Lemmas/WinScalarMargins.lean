import Lemmas.WindowFactorialBudget
open Real Filter Topology
namespace V7
theorem winScalarMargins (K : ℝ) : ∀ᶠ l : ℝ in atTop, let k := winN l; let y := l / (k:ℝ); 0 < k ∧ 1000000 ≤ y ∧ log K ≤ y/10000 ∧ log l ≤ y/10000 ∧ (k:ℝ) ≤ y/1000 ∧ y ≤ winS l ∧ winS l ≤ l/100 := by
  filter_upwards [windowParameterGeometry, winSdiv.eventually_lt_const (by norm_num : (0:ℝ)<1/100000), tendsto_log_atTop.eventually_ge_atTop (max 1000000 (log K)),eventually_gt_atTop (0:ℝ)] with l hg hd hlog hl
  obtain ⟨hs,hk,hlk,hkl,hsy,hys,hbudget⟩ := hg
  let k := winN l
  let y := l/(k:ℝ)
  change 10/11*winS l ≤ y at hsy
  have hlog1 : 1000000 ≤ log l := (le_max_left _ _).trans hlog
  have hlogK : log K ≤ log l := (le_max_right _ _).trans hlog
  have he := (div_lt_iff₀ hl).mp hd
  have hsq : (winS l)^2=l*log l := sq_sqrt (mul_nonneg hl.le (by linarith))
  have hls : log l ≤ winS l/100000 := by apply le_of_mul_le_mul_left (a := l) _ hl; nlinarith [mul_le_mul_of_nonneg_right he.le hs.le]
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  change (k:ℝ)*log l ≤ 11/10*winS l at hbudget
  have H := mul_le_mul_of_nonneg_left hlog1 hk'.le
  change 0<k ∧ 1000000 ≤ y ∧ log K ≤ y/10000 ∧ log l ≤ y/10000 ∧ (k:ℝ) ≤ y/1000 ∧ y ≤ winS l ∧ winS l ≤ l/100
  exact ⟨hk,by linarith,by linarith,by linarith,by linarith,hys,by linarith⟩
end V7
