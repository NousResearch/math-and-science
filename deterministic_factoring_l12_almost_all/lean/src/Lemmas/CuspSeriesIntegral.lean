import Lemmas.LatticeJSeparation
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
abbrev CuspCoeff := rc.range
abbrev CuspSeries := PowerSeries.map (rc.range.subtype)
lemma cuspFourIntegral : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 E₄ := by
  refine ⟨PowerSeries.mk (fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℕ)), ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change _ = (PowerSeries.coeff n) (qExpansion 1 (E (k:=4) (by decide)))
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide), show bernoulli 4 = -1 / 30 by decide +kernel]
  split_ifs <;> norm_num
  exact Or.inl (map_ofNat rc.range.subtype 240)
private lemma six_int : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 E₆ := by
  refine ⟨PowerSeries.mk (fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℕ)), ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change _ = (PowerSeries.coeff n) (qExpansion 1 (E (k:=6) (by decide)))
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide), show bernoulli 6 = 1 / 42 by decide +kernel]
  split_ifs <;> norm_num
  exact Or.inl (map_ofNat rc.range.subtype 504)
private lemma inv1728_mem : (1 / 1728 : ℂ) ∈ CuspCoeff := by
  let a : R6 := IsLocalization.Away.invSelf (6:ℤ)
  have h := congrArg rc (IsLocalization.Away.mul_invSelf (S:=R6) (6:ℤ))
  change rc (algebraMap ℤ R6 6 * a) = rc 1 at h
  rw [map_mul, map_one] at h
  have ha : rc ((algebraMap ℤ R6) 6) = 6 := IsLocalization.Away.lift_eq (6:ℤ) (g:=Int.castRingHom ℂ) (by norm_num) 6
  rw [ha] at h
  refine ⟨27*a^6, ?_⟩
  have hh : rc a = 1/6 := by linear_combination h/6
  rw [map_mul, map_pow, hh, map_ofNat]
  norm_num
lemma cuspDeltaIntegral : ∃ t : PowerSeries CuspCoeff, CuspSeries t = qExpansion 1 discriminant := by
  obtain ⟨a,ha⟩ := cuspFourIntegral
  obtain ⟨b,hb⟩ := six_int
  let c : CuspCoeff := ⟨_,inv1728_mem⟩
  refine ⟨PowerSeries.C c * (a^3-b^2), ?_⟩
  let A : ModularForm _ 12 := (E₄.pow 3).mcast (by decide)
  let B : ModularForm _ 12 := (E₆.pow 2).mcast (by decide)
  have hA : ⇑A = ⇑(E₄.pow 3) := by rfl
  have hB : ⇑B = ⇑(E₆.pow 2) := by rfl
  have hf : discriminant = (1/1728:ℂ) • ⇑(A-B) := by
    change discriminant = (1/1728:ℂ) • (⇑A - ⇑B)
    rw [hA, hB, ModularForm.coe_pow, ModularForm.coe_pow]
    funext z; rw [discriminant_eq_E₄_cube_sub_E₆_sq]; simp; ring
  rw [hf, ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_SL, PowerSeries.smul_eq_C_mul]
  change _ = _ * qExpansion 1 (⇑A - ⇑B)
  rw [ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_SL, hA,hB, ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL, ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL]
  simp [CuspSeries, ←ha, ←hb, c]
theorem cuspDeltaUnit : ∃ t : (PowerSeries rc.range)ˣ, PowerSeries.X * PowerSeries.map rc.range.subtype (t : PowerSeries rc.range) = qExpansion 1 discriminant := by
  obtain ⟨d,hd⟩ := cuspDeltaIntegral
  have h0 : PowerSeries.coeff 0 (qExpansion 1 discriminant) = 0 := PowerSeries.coeff_of_lt_order 0 (by rw [discriminant_qExpansion_order]; decide)
  have he : PowerSeries.constantCoeff d = 0 := by
    apply Subtype.ext
    simpa [←hd, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  obtain ⟨t, hdt⟩ := PowerSeries.X_dvd_iff.mpr he
  have ht : PowerSeries.constantCoeff t = 1 := by
    apply Subtype.ext
    have h1 := discriminant_qExpansion_coeff_one
    rw [←hd,hdt,map_mul,PowerSeries.map_X] at h1
    change rc.range.subtype (PowerSeries.constantCoeff t) = 1
    simpa only [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply] using h1
  have hu : IsUnit t := PowerSeries.isUnit_iff_constantCoeff.mpr (ht.symm ▸ isUnit_one)
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec, ←hd,hdt,map_mul,PowerSeries.map_X]
end
end V7
