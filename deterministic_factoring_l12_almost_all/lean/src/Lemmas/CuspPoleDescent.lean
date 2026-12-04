import Lemmas.CuspSeriesIntegral
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private lemma div_integral (k : ℤ) (f : ModularForm 𝒮ℒ k) (h0 : PowerSeries.coeff 0 (qExpansion 1 f) = 0) (h : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 f) : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 (CuspForm.discriminantEquiv (f.toCuspForm h0)) := by
  obtain ⟨d,hd⟩ := h
  have he : PowerSeries.constantCoeff d = 0 := by
    apply Subtype.ext
    simpa [←hd, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  obtain ⟨s,hs⟩ := PowerSeries.X_dvd_iff.mpr he
  obtain ⟨u,hu⟩ := cuspDeltaUnit
  have hq := qExpansion_eq_qExpansion_discriminant_mul f h0
  rw [←hd,hs,map_mul,PowerSeries.map_X,←hu,mul_assoc] at hq
  have hq' := mul_left_cancel₀ PowerSeries.X_ne_zero hq
  refine ⟨(↑u⁻¹ : PowerSeries CuspCoeff)*s, ?_⟩
  rw [map_mul,hq', ←mul_assoc, ←map_mul, Units.inv_mul, map_one,one_mul]
private lemma four_zero : PowerSeries.constantCoeff (qExpansion 1 E₄) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact EisensteinSeries.E_qExpansion_coeff_zero (k:=4) (by decide) (by decide)
lemma cuspJPQuotient (z : ℍ) : jp z = E₄ z ^ 3 / discriminant z := by
  unfold jp jInv
  rw [disc_eq_modularDiscriminant, aa_eq_neg_E₄_div]
  ring
private lemma weight0 (f : ModularForm 𝒮ℒ 0) (h : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 f) : ∃ d : R6, ∀ z, rc d = f z := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨c,hc⟩ := f.eq_const_of_weight_zero
  have he : c = PowerSeries.coeff 0 (qExpansion 1 f) := by
    have hl := ModularFormClass.tendsto_atImInfty f (by norm_num) one_mem_strictPeriods_SL
    have hl' : Filter.Tendsto (⇑f) atImInfty (nhds c) := by rw [hc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hl' hl
  obtain ⟨d,hd⟩ := (PowerSeries.coeff 0 t).property
  refine ⟨d, fun z => ?_⟩
  rw [show f z = c from congrFun hc z, he, ← ht,PowerSeries.coeff_map]
  exact hd
private lemma lead_split (n : ℕ) (f : ModularForm 𝒮ℒ (12 * (n+1:ℕ))) (h : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 f) : ∃ (d : R6) (g : ModularForm 𝒮ℒ (12*(n:ℤ))), (∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 g) ∧ ∀ z : ℍ, g z = (f z - rc d * (E₄ z)^ (3*(n+1))) / discriminant z := by
  obtain ⟨t,ht⟩ := h
  let c := PowerSeries.constantCoeff t
  obtain ⟨d,hd⟩ := c.property
  let A : ModularForm 𝒮ℒ (12 * (n+1:ℕ)) := (E₄.pow (3*(n+1))).mcast (by push_cast; ring)
  have hA : ⇑A = ⇑(E₄.pow (3*(n+1))) := ModularForm.coe_mcast ..
  let U := f - (c:ℂ) • A
  obtain ⟨a,ha⟩ := cuspFourIntegral
  have hq : qExpansion 1 U = CuspSeries (t - PowerSeries.C c * a ^ (3*(n+1))) := by
    change qExpansion 1 (⇑f - ⇑((c:ℂ) • A)) = _
    rw [ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_SL, FunLike.coe_smul, ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_SL]
    rw [hA,ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL, PowerSeries.smul_eq_C_mul,←ht,←ha]
    simp [CuspSeries]
  have h0 : PowerSeries.coeff 0 (qExpansion 1 U) = 0 := by
    have ha0 : PowerSeries.constantCoeff a = 1 := by
      apply Subtype.ext
      have := four_zero
      rw [←ha,←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
      exact this
    rw [hq,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ha0,c]
  let G := CuspForm.discriminantEquiv (U.toCuspForm h0)
  let g : ModularForm 𝒮ℒ (12*(n:ℤ)) := G.mcast (by push_cast; ring)
  have hg : ⇑g = ⇑G := ModularForm.coe_mcast ..
  refine ⟨d,g,?_, fun z => ?_⟩
  · rw [hg]; exact div_integral _ U h0 ⟨_,hq.symm⟩
  · rw [congrFun hg z]; dsimp only [G]; rw [CuspForm.discriminantEquiv_apply,ModularForm.toCuspForm_apply]
    change (f z - (c:ℂ)* A z) / _ = _
    rw [congrFun (hA.trans (ModularForm.coe_pow _ _)) z,hd]; rfl
theorem cuspPoleDescent (n : ℕ) (f : ModularForm 𝒮ℒ (12*(n:ℤ))) (h : ∃ t : PowerSeries rc.range, PowerSeries.map rc.range.subtype t = qExpansion 1 f) : ∃ P : Polynomial R6, ∀ z : ℍ, P.eval₂ rc (jp z) = f z / discriminant z ^ n := by
  induction n with
  | zero =>
    obtain ⟨d,hd⟩ := weight0 (f.mcast (by norm_num)) h
    refine ⟨Polynomial.C d, fun z => ?_⟩
    simpa using hd z
  | succ n ih =>
    obtain ⟨d,g,hg,he⟩ := lead_split n f h
    obtain ⟨P,hP⟩ := ih g hg
    refine ⟨P + Polynomial.C d * Polynomial.X^(n+1), fun z => ?_⟩
    rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,hP z,he z,cuspJPQuotient,div_pow,←pow_mul]
    rw [pow_succ (discriminant z)]
    field_simp [discriminant_ne_zero z]
    ring
end
end V7
