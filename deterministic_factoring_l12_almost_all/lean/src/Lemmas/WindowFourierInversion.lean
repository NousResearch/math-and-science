import Lemmas.WindowAtomsFourier
open Finset MeasureTheory Real FourierTransform Complex Set
open scoped Real FourierTransform
namespace V7
noncomputable section
def winReference (δ : ℝ) (k : ℕ) (u : ℝ) : ℝ := ∫ t : ℝ, winK δ t * winRef k (u-t)
lemma winReferenceC (δ : ℝ) (k : ℕ) : (fun x : ℝ => (winReference δ k x:ℂ)) = convolution (fun x:ℝ => (winK δ x:ℂ)) (fun x:ℝ => (winRef k x:ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext u
  calc
    _ = ∫ t:ℝ, ((winK δ t * winRef k (u-t):ℝ):ℂ) := (integral_ofReal (𝕜 := ℂ) (μ:=volume) (f := fun t:ℝ => winK δ t*winRef k (u-t))).symm
    _ = _ := by change _ = ∫ t : ℝ, (winK δ t:ℂ)*(winRef k (u-t):ℂ); simp
lemma winReferenceLower {δ : ℝ} (hd : 0 < δ) (k : ℕ) (u : ℝ) (hu : |u|+δ ≤ 4/5) : (1/8:ℝ)^(k+1)/2 ≤ winReference δ k u := by
  let f := fun t => winK δ t * winRef k (u-t)
  have kc : Continuous (winK δ) := by unfold winK triangle; fun_prop
  have K : HasCompactSupport (winK δ) := by
    apply HasCompactSupport.intro (K:=Icc (-δ) δ) isCompact_Icc
    intro t ht
    have H : 1 ≤ |t/δ| := by rw [abs_div,abs_of_pos hd,one_le_div hd]; by_contra! h; exact ht ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    simp [winK,triangle,max_eq_left (show 1-|t/δ| ≤ 0 by linarith)]
  have hf : Integrable f := (kc.mul ((winRefRegular k).1.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport K.mul_right
  have nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun t => mul_nonneg (div_nonneg (le_max_left _ _) hd.le) ((winRefRegular k).2.2 _)
  have H (t : ℝ) (ht : t∈Icc (-δ/2) (δ/2)) : (1/2/δ)*(1/8:ℝ)^(k+1) ≤ f t := by
    have ht' : |t| ≤ δ/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    apply mul_le_mul _ (windowRefLower k _ (by linarith [abs_sub u t])) (by positivity) (div_nonneg (le_max_left _ _) hd.le)
    apply div_le_div_of_nonneg_right _ hd.le
    apply le_trans _ (le_max_right _ _)
    have h := (div_le_iff₀ hd).mpr (by linarith : |t| ≤ 1/2*δ)
    rw [abs_div,abs_of_pos hd]; linarith
  have H1 := setIntegral_mono_on (s := Icc (-δ/2) (δ/2)) (integrableOn_const measure_Icc_lt_top.ne) hf.integrableOn measurableSet_Icc H
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at H1
  have H2 := setIntegral_le_integral (s := Icc (-δ/2) (δ/2)) hf nn
  have e : (δ/2- -δ/2)*((1/2/δ)*(1/8:ℝ)^(k+1)) = (1/8:ℝ)^(k+1)/2 := by field_simp; ring
  exact e ▸ H1.trans H2
theorem windowFourierInversion {δ : ℝ} (hd : 0 < δ) (Y : ℝ) (k : ℕ) (x : ℝ) : 𝓕⁻ (winDF Y (2*π*δ) (k+1)) x = winAtoms Y δ (k+1) x - (winReference δ k x:ℂ) := by
  let A := winAtoms Y δ (k+1)
  let R := fun u : ℝ => (winReference δ k u:ℂ)
  have hiA : Integrable A := winAtomsInt hd _ _
  have hiR : Integrable R := by rw [show R = _ from winReferenceC δ k]; exact Integrable.integrable_convolution _ (winKInt hd) (((winRefRegular k).1.integrable_of_hasCompactSupport (winRefRegular k).2.1).ofReal)
  have hC : Continuous (A-R) := by
    apply Continuous.sub
    · unfold A winAtoms winK triangle; fun_prop
    · rw [show R = _ from winReferenceC δ k]
      exact HasCompactSupport.continuous_convolution_right _ ((winRefRegular k).2.1.comp_left (g:=Complex.ofReal) ofReal_zero) (winKInt hd).locallyIntegrable (continuous_ofReal.comp (winRefRegular k).1)
  have H : 𝓕 (A-R) = winDF Y (2*π*δ) (k+1) := by
    funext t
    calc
      _ = 𝓕 A t - 𝓕 R t := by simp only [Real.fourier_eq,Pi.sub_apply,smul_sub]; exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr hiA) ((Real.fourierIntegral_convergent_iff _).mpr hiR)
      _ = _ := by rw [show R = _ from winReferenceC δ k]; change 𝓕 (winAtoms Y δ (k+1)) t - _ = _; rw [windowAtomsFourier hd,windowPhysicalFourier hd]; unfold winDF;ring
  have hidx : Integrable (winDF Y (2*π*δ) (k+1)) := by
    let C := ‖winHat Y 0‖^(k+1)+1
    have CC : 0 ≤ C := by dsimp [C];positivity
    apply ((winDenInt (show 0 < 2*π*δ by positivity)).1.const_mul (C*5)).mono'
    · apply Continuous.aestronglyMeasurable
      have c : Continuous (fun t:ℝ => 2*π*t) := by fun_prop
      exact ((((winHatCont Y).comp c).pow _).sub ((winTentCont.comp c).pow _) |>.mul (winTentCont.comp (continuous_const.mul continuous_id)))
    · filter_upwards with t
      have hb : ‖winHat Y (2*π*t)^(k+1)-tent (2*π*t)^(k+1)‖ ≤ C := by apply (norm_sub_le _ _).trans; simp only [norm_pow]; exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (winHatNorm Y _) _) (pow_le_one₀ (norm_nonneg _) (winTentOne _))
      have HH := mul_le_mul hb (winTentMajor ((2*π*δ)*t)) (norm_nonneg _) CC
      simpa only [winDF,norm_mul,mul_assoc] using HH
  rw [←H]
  exact (hiA.sub hiR).fourierInv_fourier_eq (H ▸ hidx) hC.continuousAt
end
end V7
