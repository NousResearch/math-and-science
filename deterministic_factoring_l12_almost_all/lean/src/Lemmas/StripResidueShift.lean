import Mathlib
open Set Filter Complex MeasureTheory Topology
namespace V7
noncomputable def stripPt (x v : ℝ) : ℂ := (x:ℂ)+v*I
private theorem poleEval (a T : ℝ) (ha : a≠0) : (∫ v in -T..T, ((a:ℂ)+(v:ℂ)*I)⁻¹) = ((2*Real.arctan (T/a):ℝ):ℂ) := by
  let f (v:ℝ) := ((a:ℂ)+(v:ℂ)*I)⁻¹
  have hn (v:ℝ) : (a:ℂ)+(v:ℂ)*I ≠ 0 := by intro e; exact ha (by simpa using congrArg re e)
  have hc : Continuous f := by dsimp [f];fun_prop (disch:=exact hn _)
  have h (v:ℝ) : f v+f (-v) = ((2*(a/(a^2+v^2)):ℝ):ℂ) := by
    apply Complex.ext <;> simp only [ofReal_re,ofReal_im] <;> simp [f, Complex.inv_re,Complex.inv_im, Complex.normSq_apply,Complex.add_re,Complex.add_im] <;> ring
  have hi := intervalIntegral.integral_add (μ:=volume) (hc.intervalIntegrable (a:=-T) (b:=T)) ((hc.comp continuous_neg).intervalIntegrable (a:=-T) (b:=T))
  simp only [Function.comp_def,h,intervalIntegral.integral_comp_neg,neg_neg,intervalIntegral.integral_ofReal] at hi
  have e : (∫ v in -T..T, 2*(a/(a^2+v^2))) = 4*Real.arctan (T/a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ => 2*Real.arctan (v/a))]
    · rw [neg_div,Real.arctan_neg];ring
    · intro v _; have H := ((Real.hasDerivAt_arctan (v/a)).comp v ((hasDerivAt_id v).div_const a)).const_mul 2
      convert H using 1; dsimp; field_simp [ha]
    · apply Continuous.intervalIntegrable;fun_prop (disch:= intro v; nlinarith [sq_pos_of_ne_zero ha,sq_nonneg v])
  rw [e] at hi; push_cast at hi ⊢; change (∫ v in -T..T, f v) = _; linear_combination -(1/2:ℂ)*hi

theorem stripResidueShift {l r : ℝ} (hl:l<1) (hr:1<r) (f g:ℂ→ℂ) (A:ℂ)
 (hd:∀ z:ℂ, z.re∈Icc l r → DifferentiableAt ℂ g z)
 (he:∀ z:ℂ, z.re∈Icc l r → z≠1 → g z = f z - A/(z-1))
 (hL:Integrable (fun v => f (stripPt l v))) (hR:Integrable (fun v => f (stripPt r v)))
 (hlim : ∀ s:ℝ, s=1 ∨ s= -1 → Tendsto (fun T => ∫ x in l..r, g (stripPt x (s*T))) atTop (𝓝 0)) : (∫ v, f (stripPt r v)) = (2*Real.pi:ℝ)*A+(∫ v, f (stripPt l v)) := by
  have rect (T:ℝ) : (∫ x in l..r, g (stripPt x (-T))) - (∫ x in l..r, g (stripPt x T)) + I*(∫ v in -T..T, g (stripPt r v)) - I*(∫ v in -T..T, g (stripPt l v)) = 0 := by
    have H := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g (stripPt l (-T)) (stripPt r T)
    have hlr := hl.le.trans hr.le
    simp [stripPt,min_eq_left hlr,max_eq_right hlr,uIcc_of_le hlr,smul_eq_mul] at H ⊢
    exact H (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt) (fun z hz => (hd z ⟨hz.1.1.le,hz.1.2.le⟩).differentiableWithinAt)
  have ve (x:ℝ) (hx:x∈Icc l r) (hx':x≠1) (hi:Integrable (fun v => f (stripPt x v))) (T:ℝ) : (∫ v in -T..T, g (stripPt x v)) = (∫ v in -T..T, f (stripPt x v)) - A*((2*Real.arctan (T/(x-1)):ℝ):ℂ) := by
    have hn (v:ℝ) : stripPt x v ≠ 1 := by intro e; exact hx' (by simpa [stripPt] using congrArg re e)
    have hc : Continuous (fun v:ℝ => (((x-1:ℝ):ℂ)+v*I)⁻¹) := by apply Continuous.inv₀ (by fun_prop); intro v e;apply hx'; have hh:=congrArg re e; simp at hh;linarith
    have e (v:ℝ) : g (stripPt x v) = f (stripPt x v) - A*(((x-1:ℝ):ℂ)+v*I)⁻¹ := by rw [he _ (by simpa [stripPt] using hx) (hn v),div_eq_mul_inv];congr 3; dsimp [stripPt]; push_cast;ring
    simp_rw [e]; rw [intervalIntegral.integral_sub hi.intervalIntegrable ((hc.const_mul A).intervalIntegrable _ _),intervalIntegral.integral_const_mul,poleEval _ _ (sub_ne_zero.mpr hx')]
  have vlim (x:ℝ) (hx:x∈Icc l r) (hx':x≠1) (hi:Integrable (fun v => f (stripPt x v))) (p:ℝ) (hp': Tendsto (fun T:ℝ => Real.arctan (T/(x-1))) atTop (𝓝 (p/2))) : Tendsto (fun T => ∫ v in -T..T, g (stripPt x v)) atTop (𝓝 ((∫ v, f (stripPt x v))-A*p)) := by
    simp_rw [ve x hx hx' hi]; apply Tendsto.sub (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id); apply Tendsto.const_mul;apply Tendsto.ofReal;simpa only [show 2*(p/2)=p by ring] using hp'.const_mul 2
  have vr := vlim r ⟨hl.le.trans hr.le,le_rfl⟩ hr.ne' hR Real.pi (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp (tendsto_id.atTop_div_const (sub_pos.mpr hr)))
  have vl := vlim l ⟨le_rfl,hl.le.trans hr.le⟩ hl.ne hL (-Real.pi) (by rw [neg_div];exact Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp (tendsto_id.atTop_div_const_of_neg (sub_neg.mpr hl)))
  have hm := (hlim (-1) (Or.inr rfl)).sub (hlim 1 (Or.inl rfl))
  have H := (hm.add (vr.const_mul I)).sub (vl.const_mul I)
  have E := tendsto_nhds_unique_of_eventuallyEq H (tendsto_const_nhds (x:=(0:ℂ))) (Eventually.of_forall (fun T => by simpa using rect T))
  push_cast at E ⊢; apply mul_left_cancel₀ I_ne_zero;linear_combination E
end V7
