import Lemmas.WindowIntervalEnergy
import Lemmas.WindowSpectralZones
import Lemmas.WindowFourierPlancherel
open Set Real MeasureTheory FourierTransform
namespace V7
noncomputable section
lemma winTentMajor (t : ℝ) : ‖tent t‖ ≤ 5*(1+t^2)⁻¹ := by
  have h := winTentOne t
  have ht : ‖tent t‖ * t^2 ≤ 4 := by
    by_cases hz : t=0
    · simp [hz]
    · exact (le_div_iff₀ (sq_pos_of_ne_zero hz)).mp (winTentTail hz)
  rw [←div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith
lemma winTentCont : Continuous tent := by
  have eq : tent = fun t : ℝ => (((sinc (t/2))^2 : ℝ):ℂ) := by funext t; by_cases h : t=0 <;> simp [tent,h,sinc]
  rw [eq]; exact Complex.continuous_ofReal.comp ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
lemma winDenInt {d : ℝ} (hd : 0<d) : Integrable (fun t : ℝ => (1+(d*t)^2)⁻¹) ∧ (∫ t : ℝ, (1+(d*t)^2)⁻¹) = π/d := by
  refine ⟨(integrable_comp_mul_left_iff _ hd.ne').mpr integrable_inv_one_add_sq,?_⟩
  have h := Measure.integral_comp_mul_left (fun t : ℝ => (1+t^2)⁻¹) d
  simpa [abs_of_pos (inv_pos.mpr hd),smul_eq_mul,div_eq_inv_mul] using h
-- An L-infinity frequency estimate after applying the tent multiplier has an integrable inverse-transform square, with explicit bandwidth cost.
theorem windowMidEnergy {d A : ℝ} (hd : 0<d) (hA : 0≤A) {f : ℝ→ℂ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ A*‖tent (d*t)‖) : Integrable (fun x => ‖𝓕⁻ f x‖^2) ∧ (∫ x, ‖𝓕⁻ f x‖^2) ≤ A^2*(5*π/d) := by
  have G := winDenInt hd
  have b1 (t : ℝ) : ‖f t‖ ≤ (A*5)*(1+(d*t)^2)⁻¹ := by calc
    _ ≤ _ := hb t
    _ ≤ _ := mul_le_mul_of_nonneg_left (winTentMajor _) hA
    _ = _ := by ring
  have b2 (t : ℝ) : ‖f t‖^2 ≤ (A^2*5)*(1+(d*t)^2)⁻¹ := by
    have H := pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
    have ht := winTentOne (d*t)
    have ht' : ‖tent (d*t)‖^2 ≤ ‖tent (d*t)‖ := by nlinarith [mul_nonneg (norm_nonneg (tent (d*t))) (sub_nonneg.mpr ht)]
    rw [mul_pow] at H
    calc
      _ ≤ _ := H
      _ ≤ A^2*‖tent (d*t)‖ := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)
      _ ≤ A^2*(5*(1+(d*t)^2)⁻¹) := mul_le_mul_of_nonneg_left (winTentMajor _) (sq_nonneg _)
      _ = _ := by ring
  have h1 := (G.1.const_mul (A*5)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall b1)
  have h2 := (G.1.const_mul (A^2*5)).mono_nonneg (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall b2)
  have H := windowFourierPlancherel h1 ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h2)
  have hint : Integrable (fun x => ‖𝓕 f x‖^2) := (memLp_two_iff_integrable_sq_norm H.1.aestronglyMeasurable).mp H.1
  constructor
  · simpa only [Real.fourierInv_eq_fourier_neg] using hint.comp_neg
  calc
    _ = ∫ x, ‖𝓕 f x‖^2 := by simp only [Real.fourierInv_eq_fourier_neg]; exact integral_neg_eq_self (fun x : ℝ => ‖𝓕 f x‖^2) volume
    _ = _ := H.2
    _ ≤ ∫ t : ℝ, (A^2*5)*(1+(d*t)^2)⁻¹ := integral_mono h2 (G.1.const_mul _) b2
    _ = _ := by rw [integral_const_mul,G.2]; ring
end
end V7
