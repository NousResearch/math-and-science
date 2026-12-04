import Lemmas.NonprincipalGrowth
import Lemmas.LCenterLower
import Lemmas.ZeroFreeDiskLogDeriv
import Lemmas.ZetaRegGrowth
open Complex Filter Topology
namespace V7
private theorem stripDiskEst (F : ℂ → ℂ) (q : ℕ) [NeZero q] (s : ℂ) (a : ℝ) (ha : 0 < a) (hs : 1/2+a ≤ s.re) (h2 : s.re ≤ 2) (hd : Differentiable ℂ F) (hn : ∀ z : ℂ, 1/2 < z.re → F z ≠ 0) (hc : 1/4 ≤ ‖F (2+s.im*I)‖) (hF : ∀ w : ℂ, 1/2 < w.re → ‖F w‖ ≤ ‖w‖ + (‖w‖+q)*‖w‖*2) : ‖deriv F s / F s‖ ≤ 144*Real.log (q*(3+|s.im|))/a^2 := by
  let c : ℂ := 2+s.im*I
  let T : ℝ := q*(3+|s.im|)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hT : 3+|s.im| ≤ T := le_mul_of_one_le_left (by positivity) hq
  have ht : 3 ≤ T := by linarith [abs_nonneg s.im]
  have hqT : (q:ℝ) ≤ T := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg s.im])
  have hr {w : ℂ} (hw : w ∈ Metric.ball c (3/2 : ℝ)) : 1/2 < w.re := by
    have H := Complex.abs_re_le_norm (w-c); rw [← Complex.dist_eq] at H
    have HH := Metric.mem_ball.mp hw; simp [c,Complex.sub_re] at H; linarith [neg_abs_le (w.re-2)]
  have hsz {w : ℂ} (hw : w ∈ Metric.ball c (3/2 : ℝ)) : ‖w‖ ≤ 2*T := by
    have H := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    have G := norm_add_le (2:ℂ) (s.im*I); simp [Real.norm_eq_abs] at G; dsimp [c] at H; linarith
  have hg (w : ℂ) (hw : w ∈ Metric.ball c (3/2 : ℝ)) : ‖F w‖ ≤ ‖F c‖*Real.exp (6*Real.log T) := by
    rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hW := hsz hw
    calc ‖F w‖ ≤ ‖w‖ + (‖w‖+q)*‖w‖*2 := hF w (hr hw)
         _ ≤ 2*T+(2*T+T)*(2*T)*2 := by gcongr
         _ ≤ 1/4*T^6 := by
              have h4 : 81 ≤ T^4 := by convert (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 4) using 1; norm_num
              nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg T), mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ T by linarith)]
         _ ≤ ‖F c‖ * T^6 := by gcongr
  have hdist : dist s c + 2*(a/2) ≤ 3/2 := by
    rw [Complex.dist_eq]; have eq : s-c = ((s.re-2 : ℝ):ℂ) := by apply Complex.ext <;> simp [c]
    rw [eq, Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : s.re-2 ≤ 0)]; linarith
  have H := zeroFreeDiskLogDeriv (F:=F) (c:=c) (z:=s) (M:=6*Real.log T) (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by linarith))) (by positivity) hd.differentiableOn (fun w hw => hn w (hr hw)) hg hdist
  exact H.trans_eq (by dsimp [T]; ring)

theorem lStripLogDeriv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (H : ∀ z : ℂ, 1/2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → χ.LFunction z ≠ 0) (hχ : q = 1 ∨ χ ≠ 1) (s : ℂ) (a : ℝ) (ha : 0 < a) (hs : 1/2+a ≤ s.re) (h2 : s.re ≤ 2) (hp : q ≠ 1 ∨ s ≠ 1) : ‖deriv χ.LFunction s / χ.LFunction s + (if q=1 then (s-1)⁻¹ else 0)‖ ≤ 144*Real.log (q*(3+|s.im|))/a^2 := by
  by_cases hq : q = 1
  · subst q; simp only [DirichletCharacter.LFunction_modOne_eq] at H ⊢
    have hp' : s ≠ 1 := hp.resolve_left (by simp)
    have hn (z : ℂ) (hz : 1/2 < z.re) : zetaReg z ≠ 0 := by
      by_cases h : z = 1
      · simp [zetaReg,h]
      · rw [zetaReg, Function.update_of_ne h]; exact mul_ne_zero (sub_ne_zero.mpr h) (H z hz (Or.inr h))
    let c : ℂ := 2+s.im*I
    have hc : c.re = 2 := by simp [c]
    have hc' : c ≠ 1 := by intro e; simp [e] at hc
    have Hc := lCenterLower 1 χ c hc; rw [DirichletCharacter.LFunction_modOne_eq] at Hc
    have Hc' : 1 ≤ ‖c-1‖ := by have h := Complex.re_le_norm (c-1); simp [hc,Complex.sub_re] at h; linarith
    have hreg : 1/4 ≤ ‖zetaReg c‖ := by rw [zetaReg,Function.update_of_ne hc', norm_mul]; exact Hc.trans (le_mul_of_one_le_left (norm_nonneg _) Hc')
    have hd := stripDiskEst zetaReg 1 s a ha hs h2 zetaRegDiff hn hreg (by
      intro w hw; have h := zetaRegGrowth w (by linarith); apply h.trans
      simp only [Nat.cast_one]; gcongr
      · simpa using norm_sub_le w 1
      · apply (div_le_iff₀ (by linarith : 0 < w.re)).mpr; linarith)
    have he : zetaReg =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
      filter_upwards [isOpen_ne.mem_nhds hp'] with z hz; exact Function.update_of_ne hz _ _
    have hz' : deriv zetaReg s = riemannZeta s + (s-1) * deriv riemannZeta s := by
      rw [he.deriv_eq, deriv_fun_mul (c:=fun z : ℂ => z-1) (d:=riemannZeta) (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hp')]; simp
    rw [hz', he.eq_of_nhds] at hd
    have heq : deriv riemannZeta s / riemannZeta s + (s-1)⁻¹ = (riemannZeta s + (s-1)*deriv riemannZeta s) / ((s-1)*riemannZeta s) := by field_simp [H s (by linarith) (Or.inr hp'), sub_ne_zero.mpr hp']; ring
    simpa only [ite_true, heq] using hd
  · have hh := hχ.resolve_left hq
    simp only [ite_eq_right hq,add_zero]
    apply stripDiskEst χ.LFunction q s a ha hs h2 (fun z => χ.differentiableAt_LFunction z (Or.inr hh)) (fun z hz => H z hz (Or.inl hh)) (lCenterLower q χ _ (by simp))
    intro w hw; have h := nonprincipalGrowth q χ hh w (by linarith); apply h.trans
    have hq' : (q:ℝ)/w.re ≤ q*2 := by apply (div_le_iff₀ (by linarith : 0 < w.re)).mpr; nlinarith [mul_nonneg (show (0:ℝ) ≤ q by positivity) (show 0 ≤ w.re-1/2 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hq' (norm_nonneg w),sq_nonneg ‖w‖,norm_nonneg w]
end V7
