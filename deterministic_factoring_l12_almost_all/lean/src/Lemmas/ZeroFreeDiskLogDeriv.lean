import Mathlib
namespace V7
private theorem borelBound {f : ℂ → ℂ} {c z : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (hd : DifferentiableOn ℂ f (Metric.ball c R)) (h0 : f c = 0) (hRe : ∀ w ∈ Metric.ball c R, (f w).re ≤ M) (hz : z ∈ Metric.ball c R) : ‖f z‖*(R-dist z c) ≤ 2*M*dist z c := by
  let B : ℂ := (2*M : ℝ)
  have hB : ‖B‖ = 2*M := by simp [B, Real.norm_eq_abs, abs_of_pos hM]
  have hn (w : ℂ) (hw : w ∈ Metric.ball c R) : B-f w ≠ 0 := by
    intro eq
    have H := congrArg Complex.re eq
    simp only [B,Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at H
    linarith [hRe w hw]
  let g (w : ℂ) := f w / (B-f w)
  have hconst : DifferentiableOn ℂ (fun _ : ℂ => B) (Metric.ball c R) := fun _ _ => differentiableWithinAt_const _
  have hg : DifferentiableOn ℂ g (Metric.ball c R) := hd.div (hconst.sub hd) hn
  have hgc : g c = 0 := by simp [g,h0]
  have hmap : Set.MapsTo g (Metric.ball c R) (Metric.closedBall (g c) 1) := by
    intro w hw
    rw [Metric.mem_closedBall,hgc,dist_zero_right]
    change ‖f w / (B-f w)‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (hn w hw))]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, B, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr (hRe w hw))]
  have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmap hz
  rw [hgc,dist_zero_right] at H
  change ‖f z/(B-f z)‖ ≤ _ at H
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z hz))] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left (norm_sub_le B (f z)) (by positivity))
  rw [hB,one_div, ← div_eq_inv_mul, div_mul_eq_mul_div, le_div_iff₀ hR] at H'
  linarith only [H']
private theorem borelDeriv {f : ℂ → ℂ} {c z : ℂ} {R M δ : ℝ} (hR : 0 < R) (hM : 0 < M) (hδ : 0 < δ) (hd : DifferentiableOn ℂ f (Metric.ball c R)) (h0 : f c = 0) (hRe : ∀ w ∈ Metric.ball c R, (f w).re ≤ M) (hz : dist z c+2*δ ≤ R) : ‖deriv f z‖ ≤ 4*M*R/δ^2 := by
  have sub : Metric.ball z δ ⊆ Metric.ball c R := Metric.ball_subset_ball' (by linarith)
  have hz' : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  have hn (w : ℂ) (hw : w ∈ Metric.ball z δ) : ‖f w‖ ≤ 2*M*R/δ := by
    have hb := borelBound hR hM hd h0 hRe (sub hw)
    have ht := dist_triangle w z c
    have hw' := Metric.mem_ball.mp hw
    have hgap : δ ≤ R-dist w c := by linarith
    apply (le_div_iff₀ hδ).mpr
    exact (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)).trans (hb.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (sub hw)).le (by positivity)))
  have hmap : Set.MapsTo f (Metric.ball z δ) (Metric.closedBall (f z) (4*M*R/δ)) := by
    intro w hw
    rw [Metric.mem_closedBall,Complex.dist_eq]
    calc
      _ ≤ ‖f w‖+‖f z‖ := norm_sub_le _ _
      _ ≤ _ := (add_le_add (hn w hw) (hn z hz')).trans_eq (by ring)
  have H := Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono sub) hmap hδ
  exact H.trans_eq (by ring)
theorem zeroFreeDiskLogDeriv {F : ℂ → ℂ} {c z : ℂ} {R M δ : ℝ} (hR : 0 < R) (hM : 0 < M) (hδ : 0 < δ) (hd : DifferentiableOn ℂ F (Metric.ball c R)) (hn : ∀ w ∈ Metric.ball c R, F w ≠ 0) (hsize : ∀ w ∈ Metric.ball c R, ‖F w‖ ≤ ‖F c‖ * Real.exp M) (hz : dist z c+2*δ ≤ R) : ‖deriv F z / F z‖ ≤ 4*M*R/δ^2 := by
  have hD : DifferentiableOn ℂ (fun w => deriv F w / F w) (Metric.ball c R) := (hd.deriv Metric.isOpen_ball).div hd hn
  obtain ⟨f,h0,hf⟩ := hD.isExactOn_ball.with_val_at c 0
  let E (w : ℂ) := F w / Complex.exp (f w)
  have he (w : ℂ) (hw : w ∈ Metric.ball c R) : HasDerivAt E 0 w := by
    have H := ((hd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt).div (hf w hw).cexp (Complex.exp_ne_zero _)
    convert H using 1
    field_simp [hn w hw]; ring
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hF (w : ℂ) (hw : w ∈ Metric.ball c R) : F w = F c * Complex.exp (f w) := by
    have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected (fun x hx => (he x hx).differentiableAt.differentiableWithinAt) (fun x hx => (he x hx).deriv) hw hc
    change F w / Complex.exp (f w) = F c / Complex.exp (f c) at H
    rw [h0, Complex.exp_zero, div_one] at H
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp H
  have hRe (w : ℂ) (hw : w ∈ Metric.ball c R) : (f w).re ≤ M := by
    have H := hsize w hw
    rw [hF w hw,norm_mul,Complex.norm_exp] at H
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn c hc))).mp H)
  have hzz : z ∈ Metric.ball c R := Metric.mem_ball.mpr (by linarith)
  rw [← (hf z hzz).deriv]
  exact borelDeriv hR hM hδ (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt) h0 hRe hz
end V7
