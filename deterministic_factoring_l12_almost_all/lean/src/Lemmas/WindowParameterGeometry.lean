import Lemmas.WindowQuantitative
open Real Filter Topology
namespace V7
noncomputable section
def winL (P : ℕ) : ℝ := log ((P:ℝ)/2)
def winS (l : ℝ) : ℝ := sqrt (l*log l)
def winN (l : ℝ) : ℕ := ⌈l/winS l⌉₊
lemma winLogRatio : Tendsto (fun l : ℝ => log l/l) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
lemma winSdiv : Tendsto (fun l : ℝ => winS l/l) atTop (𝓝 0) := by
  have h := continuous_sqrt.continuousAt.tendsto.comp winLogRatio
  apply Filter.Tendsto.congr' _ (show Tendsto (fun l:ℝ => sqrt (log l/l)) atTop (𝓝 0) by simpa [Function.comp_def] using h)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
  have hl' : 0 < l := by linarith
  have hh : sqrt (log l/l) = sqrt (l*log l)/l := by
    rw [sqrt_div (log_nonneg hl.le),sqrt_mul hl'.le]
    field_simp [Real.sqrt_pos.mpr hl']; rw [sq_sqrt hl'.le]
  exact hh
theorem windowParameterGeometry : ∀ᶠ l : ℝ in atTop, let s := winS l; let k := winN l; 0 < s ∧ 0 < k ∧ l ≤ k*s ∧ k*s ≤ 11/10*l ∧ (10/11)*s ≤ l/k ∧ l/k ≤ s ∧ (k:ℝ)*log l ≤ (11/10)*s := by
  have ev := winSdiv.eventually_lt_const (by norm_num : (0:ℝ)<1/10)
  filter_upwards [eventually_gt_atTop (1:ℝ),ev] with l hl hs
  have hl' : 0 < l := by linarith
  have hlog := log_pos hl
  have Spos : 0 < winS l := sqrt_pos.mpr (mul_pos hl' hlog)
  have SS : (winS l)^2=l*log l := sq_sqrt (mul_pos hl' hlog).le
  have ck : l/winS l ≤ winN l := Nat.le_ceil _
  have ck' : (winN l:ℝ) < l/winS l+1 := Nat.ceil_lt_add_one (by positivity)
  have kpos : 0<winN l := Nat.ceil_pos.mpr (div_pos hl' Spos)
  have kp : (0:ℝ) < winN l := by exact_mod_cast kpos
  have a := (div_le_iff₀ Spos).mp ck
  have b : (winN l:ℝ)*winS l ≤ 11/10*l := by
    have H := mul_lt_mul_of_pos_right ck' Spos
    field_simp at H
    have H' := (div_lt_iff₀ hl').mp hs
    nlinarith
  dsimp only
  refine ⟨Spos,kpos,a,b,(le_div_iff₀ kp).mpr (by linarith), (div_le_iff₀ kp).mpr (by linarith),?_⟩
  apply le_of_mul_le_mul_right (a := winS l) _ Spos
  nlinarith [mul_le_mul_of_nonneg_right b hlog.le]
end
end V7
