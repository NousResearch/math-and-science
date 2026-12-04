import Lemmas.CuspSeriesIntegral
open UpperHalfPlane ModularForm
open scoped ModularForm Manifold MatrixGroups
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
private lemma qdiff : MDiff Q := by
  change MDiff (Function.Periodic.qParam 1 ∘ UpperHalfPlane.coe)
  exact (show Differentiable ℂ (Function.Periodic.qParam 1) by unfold Function.Periodic.qParam; fun_prop).comp_mdifferentiable mdifferentiable_coe
private lemma qper : Function.Periodic (Q ∘ (ofComplex : ℂ → ℍ)) ((1:ℝ):ℂ) := by
  apply periodic_comp_ofComplex
  intro z
  rw [coe_vadd]; simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one]
  rw [add_comm]; exact Complex.exp_periodic _
private lemma tailSum (u : (PowerSeries CuspCoeff)ˣ) (hu : PowerSeries.X * CuspSeries (u : PowerSeries CuspCoeff) = qExpansion 1 discriminant) (z : ℍ) : HasSum (fun n => (CuspSeries (u : PowerSeries CuspCoeff)).coeff n * (Q z)^n) (discriminant z / Q z) := by
  let q := Q z
  have hn : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hd := ModularForm.hasSum_qExpansion CuspForm.discriminant (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL z
  change HasSum (fun n => (qExpansion 1 discriminant).coeff n * q^n) (discriminant z) at hd
  have ht := ((hasSum_nat_add_iff' 1).2 hd).div_const q
  rw [← hu] at ht
  simp only [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.coeff_succ_X_mul] at ht
  apply ht.congr_fun
  intro n
  change _ * q^n = _ * q^(n+1)/q
  rw [pow_succ]; field_simp
/-- The normalized discriminant and its formal inverse evaluate on the entire punctured unit disc. -/
theorem cuspNormalizedDeltaSeries : ∃ t : (PowerSeries rc.range)ˣ, (PowerSeries.X * CuspSeries (t : PowerSeries CuspCoeff) = qExpansion 1 discriminant) ∧ ∀ z : ℍ, HasSum (fun n => (CuspSeries (t : PowerSeries CuspCoeff)).coeff n * (Q z)^n) (discriminant z / Q z) ∧ HasSum (fun n => (CuspSeries (↑t⁻¹ : PowerSeries CuspCoeff)).coeff n * (Q z)^n) (Q z / discriminant z) := by
  obtain ⟨u,hu⟩ := cuspDeltaUnit
  let f : ℍ → ℂ := discriminant / Q
  have hn (z : ℍ) : f z ≠ 0 := div_ne_zero (discriminant_ne_zero z) (Function.Periodic.qParam_ne_zero _)
  have hs := tailSum u hu
  have ht : Filter.Tendsto f atImInfty (nhds ((CuspSeries (u : PowerSeries CuspCoeff)).coeff 0)) := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (by norm_num) hs
  have h0 := discriminant_qExpansion_coeff_one
  rw [←hu] at h0
  have h1 : (CuspSeries (u : PowerSeries CuspCoeff)).coeff 0 = 1 := by simpa only [PowerSeries.coeff_succ_X_mul] using h0
  rw [h1] at ht
  have hfp : Function.Periodic (f ∘ (ofComplex : ℂ → ℍ)) ((1:ℝ):ℂ) := (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL).div qper
  have hgp : Function.Periodic (f⁻¹ ∘ (ofComplex : ℂ → ℍ)) ((1:ℝ):ℂ) := fun x => congrArg Inv.inv (hfp x)
  have hfd : MDiff f := CuspForm.discriminant.holo'.div qdiff (fun z => Function.Periodic.qParam_ne_zero _)
  have hgd := hfd.inv hn
  have hfb : IsBoundedAtImInfty f := ht.isBigO_one ℝ
  have hgb : IsBoundedAtImInfty f⁻¹ := (ht.inv₀ one_ne_zero).isBigO_one ℝ
  have hfa := UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num : 0 < (1:ℝ)) hfp hfd hfb
  have hga := UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num : 0 < (1:ℝ)) hgp hgd hgb
  have he : CuspSeries (u : PowerSeries CuspCoeff) = qExpansion 1 f := by
    let F : C(ℍ,ℂ) := ⟨f,hfd.continuous⟩
    apply PowerSeries.ext
    intro n
    exact UpperHalfPlane.qExpansion_coeff_unique F (h:=1) (c:=fun k => (CuspSeries (u : PowerSeries CuspCoeff)).coeff k) (by norm_num) hfa hs n
  have hg := UpperHalfPlane.qExpansion_mul hfa hga
  have hfg : f * f⁻¹ = 1 := by funext z; exact mul_inv_cancel₀ (hn z)
  rw [hfg, UpperHalfPlane.qExpansion_one, ←he] at hg
  have hi : CuspSeries (↑u⁻¹ : PowerSeries CuspCoeff) = qExpansion 1 f⁻¹ := by
    calc
      _ = CuspSeries (↑u⁻¹ : PowerSeries CuspCoeff) * 1 := (mul_one _).symm
      _ = _ := by rw [hg, ←mul_assoc, ←map_mul, Units.inv_mul, map_one, one_mul]
  refine ⟨u,hu,fun z => ⟨hs z, ?_⟩⟩
  rw [hi, ←inv_div (discriminant z) (Q z)]
  exact UpperHalfPlane.hasSum_qExpansion (by norm_num) hgp hgd hgb z
end
end V7
