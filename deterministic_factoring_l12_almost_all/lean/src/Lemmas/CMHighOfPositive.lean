import Lemmas.CMHighOfMoment
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private lemma cmIzero : HasDerivAt jp 0 Complex.I := by
  have hw : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by apply UpperHalfPlane.ext; rw [modular_S_smul]; change (-Complex.I)⁻¹=Complex.I; simp
  have h := SlashInvariantForm.slash_action_eqn' (Γ:=𝒮ℒ) E₆ (γ:=(Matrix.SpecialLinearGroup.mapGL ℝ) ModularGroup.S) ⟨ModularGroup.S,rfl⟩ UpperHalfPlane.I
  have h6 : E₆ (ModularGroup.S • UpperHalfPlane.I) = Complex.I^(6:ℤ)* E₆ UpperHalfPlane.I := by simpa [Matrix.SpecialLinearGroup.mapGL,ModularGroup.coe_S] using h
  rw [hw] at h6
  have hi6 : Complex.I^(6:ℤ)= -1 := by norm_num [show (6:ℤ)=(2:ℕ)*3 by decide, pow_mul,Complex.I_sq]
  rw [hi6] at h6
  have h6' : E₆ UpperHalfPlane.I=0 := by linear_combination h6/2
  simpa [h6'] using jp_hasDerivAt_eis UpperHalfPlane.I
private abbrev cmQ := Function.Periodic.qParam 1
private abbrev cmR := Real.exp (-2*Real.pi)
private abbrev periodC : ℂ := 2*(Real.pi:ℂ)*Complex.I
private lemma cmQI : cmQ Complex.I=(cmR:ℂ) := by
  unfold cmQ cmR Function.Periodic.qParam
  rw [Complex.ofReal_exp]; push_cast; simp [mul_assoc]
private lemma cmQd (z:ℂ) : HasDerivAt cmQ (cmQ z*periodC) z := by
  have H := (Complex.hasDerivAt_exp (periodC*z)).comp z ((hasDerivAt_id z).const_mul periodC)
  change HasDerivAt (fun x : ℂ => Complex.exp (periodC*x/(1:ℝ))) (Complex.exp (periodC*z/(1:ℝ))*periodC) z
  simpa [Function.comp_def] using H
private lemma cmSignedMoment (d:ℂ) (c:ℕ→ℂ) (hS : ∀ z : ℍ, HasSum (fun n => c n*(cmQ z)^(n+1)) (jp z-(cmQ z)⁻¹-d)) : HasSum (fun n => c n*(n+1:ℕ)*(cmR:ℂ)^n) (1/(cmR:ℂ)^2) := by
  let u : ℍ := ⟨⟨0,1/2⟩,by change (0:ℝ)<1/2; norm_num⟩
  let U : Set ℂ := {z | 1/2 < z.im}
  let F (n : ℕ) (z : ℂ) := c n*(cmQ z)^(n+1)
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hI : Complex.I∈U := by change (1:ℝ)/2<Complex.I.im; norm_num
  have HU (z) (hz : z∈U) : ‖cmQ z‖≤‖cmQ u‖ := by
    simp only [cmQ,Function.Periodic.norm_qParam,div_one]
    apply Real.exp_le_exp.mpr
    change (1:ℝ)/2<z.im at hz
    change -2*Real.pi*z.im ≤ -2*Real.pi*(1/2)
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hz)]
  have H := Complex.hasSum_deriv_of_summable_norm (z:=Complex.I) (u:=fun n => ‖F n u‖) (F:=F) ((hS u).summable.norm) (fun n => by unfold F; fun_prop) ho (fun n z hz => by simp only [F,norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (HU z hz) _) (norm_nonneg _)) hI
  have he : (fun z => ∑' n, F n z) =ᶠ[nhds Complex.I] (fun z => jp z-(cmQ z)⁻¹-d) := by
    filter_upwards [ho.mem_nhds hI] with z hz
    have hz' : 0<z.im := lt_trans (by norm_num : (0:ℝ)<1/2) hz
    exact (hS ⟨z,hz'⟩).tsum_eq
  rw [he.deriv_eq] at H
  have hQ := cmQd Complex.I
  have hq : cmQ Complex.I ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hright := (cmIzero.sub (hQ.inv hq)).sub_const d
  change HasDerivAt (fun z => jp z-(cmQ z)⁻¹-d) _ Complex.I at hright
  rw [hright.deriv] at H
  have ht (n:ℕ) : deriv (F n) Complex.I = (c n*(n+1:ℕ)*(cmR:ℂ)^n)*(cmQ Complex.I*periodC) := by
    exact (((hQ.fun_pow (n+1)).const_mul (c n)).congr_deriv (by simp [cmQI];ring)).deriv
  simp only [ht] at H
  have hper : periodC ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hsc : cmQ Complex.I*periodC ≠ 0 := mul_ne_zero hq hper
  have HF := H.div_const (cmQ Complex.I*periodC)
  convert HF using 1
  · funext n; field_simp
  · rw [←cmQI]; field_simp [hper,hq];ring
/-- Nonnegative Laurent coefficients alone imply injectivity modulo integer translation on Im z > 1. -/
theorem cmHighOfPositive (d : ℂ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h : ∀ z : ℍ, let q := Function.Periodic.qParam 1 z; HasSum (fun n => (a n:ℂ)*q^(n+1)) (jp z-q⁻¹-d)) : CMHighSeparation := by
  apply cmHighOfMoment d (fun n => (a n:ℂ)) h
  have H := cmSignedMoment d (fun n => (a n:ℂ)) h
  apply Complex.hasSum_ofReal.mp
  push_cast
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha _)] using H
end
end V7
