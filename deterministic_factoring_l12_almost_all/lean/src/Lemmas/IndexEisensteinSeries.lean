import Lemmas.IndexCShape
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
def idxE4 (n:ℕ) : R6 := if n=0 then 1 else 240 * (sig 3 n: R6)
def idxE6 (n:ℕ) : R6 := if n=0 then 1 else -504 * (sig 5 n: R6)
lemma idxESums (z:ℍ) : HasSum (fun n=>rc (idxE4 n)*(Q z)^n) (E₄ z) ∧ HasSum (fun n=>rc (idxE6 n)*(Q z)^n) (E₆ z) := by
  constructor
  · apply (ModularForm.hasSum_qExpansion E₄ (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL z).congr_fun
    intro n;congr 1;change _ = (PowerSeries.coeff n) (qExpansion 1 (E (k:=4) (by decide)))
    rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide),show bernoulli 4 = -1/30 by decide +kernel];split_ifs <;> simp_all [idxE4,sig,ArithmeticFunction.sigma_apply,map_ofNat] <;> ring
  · apply (ModularForm.hasSum_qExpansion E₆ (by norm_num : (0:ℝ)<1) one_mem_strictPeriods_SL z).congr_fun
    intro n;congr 1;change _ = (PowerSeries.coeff n) (qExpansion 1 (E (k:=6) (by decide)))
    rw [EisensteinSeries.E_qExpansion_coeff (by decide) (by decide),show bernoulli 6 = 1/42 by decide +kernel];split_ifs <;> simp_all [idxE6,sig,ArithmeticFunction.sigma_apply,map_ofNat] <;> norm_num
lemma idxESpecial {p:ℕ} [Fact p.Prime] (hp:3<p) (f:R6→+*ZMod p) : PowerSeries.map f (PowerSeries.mk idxE4) = PowerSeries.C (-48:ZMod p) * seriesA p ∧ PowerSeries.map f (PowerSeries.mk idxE6) = PowerSeries.C (864:ZMod p) * seriesB p := by
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 3).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h4 : (48:ZMod p)≠0 := by convert mul_ne_zero (pow_ne_zero 4 h2) h3 using 1;norm_num
  have h6 : (864:ZMod p)≠0 := by convert mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3) using 1;norm_num
  have h12 : (12:ZMod p)≠0 := by convert mul_ne_zero (pow_ne_zero 2 h2) h3 using 1;norm_num
  constructor
  · ext n;rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul];simp only [idxE4,seriesA,PowerSeries.coeff_mk];split_ifs <;> simp only [map_one,map_mul,map_ofNat,map_natCast] <;> field_simp <;> ring
  · ext n;rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul];simp only [idxE6,seriesB,PowerSeries.coeff_mk];split_ifs <;> simp only [map_one,map_mul,map_neg,map_ofNat,map_natCast] <;> field_simp <;> ring
end
end V7
