import Mathlib
open MeasureTheory FourierTransform Set Real
namespace V7
private lemma winPositiveTail {T : ℝ} (hT : 0<T) : let h := (Ioi T).indicator (fun t:ℝ => (t^2)⁻¹); Integrable h ∧ (∫ t, h t) = 1/T := by
  dsimp only
  have hpow (x : ℝ) : x^(-2:ℝ) = (x^2)⁻¹ := by rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]; norm_num
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    simpa only [←hpow] using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hT
  · rw [integral_indicator measurableSet_Ioi]
    simp only [←hpow,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hT]; norm_num [Real.rpow_neg_one]
theorem windowOuterLinf {R T A B : ℝ} (hR : 0≤R) (hT : 0<T) {f : ℝ→ℂ} (h : ∀ t, ‖f t‖ ≤ (if |t|≤R then A else 0) + (if T < abs t then B*(t^2)⁻¹ else 0)) (x : ℝ) : ‖𝓕⁻ f x‖ ≤ 2*R*A+2*B/T := by
  let P := (Ioi T).indicator (fun t:ℝ => (t^2)⁻¹)
  let L := (Icc (-R) R).indicator (fun _:ℝ => A)
  have HP : Integrable P ∧ (∫ t, P t) = 1/T := winPositiveTail hT
  have HL : Integrable L := (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hl (t : ℝ) : (if |t|≤R then A else 0) = L t := by simp [L,indicator,mem_Icc,abs_le]
  have hp (t : ℝ) : (if T < abs t then B*(t^2)⁻¹ else 0) = B*(P t+P (-t)) := by
    by_cases h1 : T<t
    · have h2 : ¬T< -t := by linarith
      simp [P,h1,h2,abs_of_pos (by linarith : 0<t)]
    · by_cases h2 : T< -t
      · simp [P,h1,h2,abs_of_neg (by linarith : t<0)]
      · have ht : |t|≤T := abs_le.mpr ⟨by linarith, by linarith⟩
        simp [P,h1,h2,not_lt.mpr ht]
  have h2 : Integrable (fun t => B*(P t+P (-t))) := (HP.1.add HP.1.comp_neg).const_mul B
  have hc : Integrable (fun t => L t+B*(P t+P (-t))) := HL.add h2
  have hi : (∫ t, L t) = (2*R)*A := by dsimp only [L]; rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]; ring
  rw [Real.fourierInv_eq]
  calc
    _ ≤ ∫ t, (L t+B*(P t+P (-t))) := norm_integral_le_of_norm_le hc (Filter.Eventually.of_forall fun t => by simpa only [Circle.norm_smul,hl,hp] using h t)
    _ = _ := by rw [integral_add HL h2, hi,integral_const_mul,integral_add HP.1 HP.1.comp_neg,integral_neg_eq_self P volume,HP.2]; ring
end V7
