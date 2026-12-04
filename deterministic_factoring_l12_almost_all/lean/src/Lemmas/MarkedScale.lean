import Lemmas.SmoothWindows
namespace V7
open Real
theorem markedScale (p : ℕ) (hl : 1000000 ≤ log (p:ℝ)) (hg : good p) : (p:ℝ)/scale p 3 ≤ ((window p).card:ℝ) * (sqrt p/(90*log p)-5)/2 := by
  let l := log (p:ℝ)
  let S := sqrt l * sqrt (log l)
  change 1000000 ≤ l at hl
  have hl0 : 0<l := by linarith
  have hp0 : 0 < (p:ℝ) := by by_contra! e; have ep : (p:ℝ)=0 := le_antisymm e (Nat.cast_nonneg _); simp [l,ep] at hl; linarith
  have hll : 1 ≤ log l := by apply (le_log_iff_exp_le hl0).mpr; linarith [exp_one_lt_three]
  have hs : sqrt l ≤ S := by dsimp [S]; apply le_mul_of_one_le_right (sqrt_nonneg _); exact (le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hll)
  have hb : 360*l ≤ exp S := by
    have H := pow_div_factorial_le_exp (sqrt l) (sqrt_nonneg _) 4
    rw [show (sqrt l)^4=l^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hl0.le]] at H
    norm_num at H
    nlinarith [exp_le_exp.mpr hs, mul_nonneg hl0.le (sub_nonneg.mpr hl)]
  have hrt : 900*l ≤ sqrt p := by
    have H := pow_div_factorial_le_exp (l/2) (by positivity) 2
    rw [exp_half, show exp l = (p:ℝ) from exp_log hp0] at H
    norm_num at H
    nlinarith [mul_nonneg hl0.le (sub_nonneg.mpr hl)]
  have he (c:ℝ) : scale p c = exp (c*S) := by unfold scale; rw [show (1-1/2:ℝ)=1/2 by norm_num,←sqrt_eq_rpow,←sqrt_eq_rpow]; dsimp [S,l]; ring_nf
  have e3 : scale p 3=scale p 2*exp S := by rw [he,he,←exp_add]; congr 1;ring
  have e2 : 0<scale p 2 := by rw [he]; positivity
  have r : 2*(sqrt p/(360*l)) ≤ sqrt p/(90*l)-5 := by field_simp [hl0.ne']; linarith
  have hh : sqrt p/scale p 2 ≤ ((window p).card:ℝ) := hg
  change (p:ℝ)/scale p 3 ≤ ((window p).card:ℝ) * (sqrt p/(90*l)-5)/2
  calc
    (p:ℝ)/scale p 3 ≤ (p:ℝ)/(scale p 2*(360*l)) := by rw [e3]; exact div_le_div_of_nonneg_left hp0.le (by positivity) (mul_le_mul_of_nonneg_left hb e2.le)
    _ = sqrt p/scale p 2 * (sqrt p/(360*l)) := by rw [div_mul_div_comm,Real.mul_self_sqrt hp0.le]
    _ ≤ ((window p).card:ℝ)*(sqrt p/(360*l)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (window p).card)]
end V7
