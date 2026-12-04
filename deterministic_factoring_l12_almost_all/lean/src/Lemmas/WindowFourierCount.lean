import Lemmas.WindowMidEnergy
import Lemmas.WindowOuterLinf
open Real Set MeasureTheory FourierTransform
open scoped Real
namespace V7
noncomputable section
def winDF (Y d : ℝ) (k : ℕ) (t : ℝ) : ℂ := (winHat Y (2*π*t)^k-tent (2*π*t)^k)*tent (d*t)
lemma winHatCont (Y : ℝ) : Continuous (winHat Y) := by unfold winHat; fun_prop
private lemma winCutCount {P : ℕ} (hP : 0 < P) (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ 2*P) {d R T l m b a : ℝ} (hd : 0 < d) (hR : 0 < R) (hT : R ≤ T) (hm : 0 ≤ m) (ha : 0 ≤ a) {F : ℝ→ℂ} (meas : Measurable F) (low : ∀ t, |t| ≤ R → ‖F t‖ ≤ l) (mid : ∀ t, R < abs t → |t| ≤ T → ‖F t‖ ≤ m*‖tent (d*t)‖) (high : ∀ t, T < abs t → ‖F t‖ ≤ b*(t^2)⁻¹) (hglob : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖F t‖ ≤ C*‖tent (d*t)‖) (gap : ∀ p ∈ S, ∀ x ∈ winI P p, a+(2*R*l+2*b/T) ≤ ‖𝓕⁻ F x‖) : (S.card:ℝ)*(2*winRad P)*a^2 ≤ m^2*(5*π/d) := by
  obtain ⟨C,hC,h⟩ := hglob
  have hF := ((winDenInt hd).1.const_mul (C*5)).mono' meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => calc
    ‖F t‖ ≤ _ := h t
    _ ≤ _ := mul_le_mul_of_nonneg_left (winTentMajor _) hC
    _ = _ := by ring)
  let U := {t:ℝ | R < abs t ∧ |t| ≤ T}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_abs).inter (measurableSet_le measurable_abs measurable_const)
  let M := U.indicator F
  let O := Uᶜ.indicator F
  have hMi : Integrable M := hF.indicator hU
  have hOi : Integrable O := hF.indicator hU.compl
  have sqM := windowMidEnergy hd hm (meas.indicator hU) (show ∀ t, ‖M t‖ ≤ m*‖tent (d*t)‖ by
    intro t; by_cases ht : t∈U
    · simpa only [M, indicator_of_mem ht] using mid t ht.1 ht.2
    · simp [M,ht, mul_nonneg hm (norm_nonneg _)])
  have bo (x : ℝ) := windowOuterLinf hR.le (hR.trans_le hT) (f := O) (show ∀ t, ‖O t‖ ≤ (if |t|≤R then l else 0)+(if T<abs t then b*(t^2)⁻¹ else 0) by
    intro t
    by_cases h1 : |t|≤R
    · have h2 : ¬T<abs t := not_lt.mpr (h1.trans hT)
      have hn : t∉U := fun ht => (not_lt.mpr h1) ht.1
      simpa [O,hn,h1,h2] using low t h1
    · by_cases h2 : T<abs t
      · have hn : t∉U := fun ht => (not_lt.mpr ht.2) h2
        simpa [O,hn,h1,h2] using high t h2
      · have hn : t∈U := ⟨lt_of_not_ge h1,le_of_not_gt h2⟩
        simp [O,hn,h1,h2]) x
  have decomp : F = M + O := by funext t; by_cases ht : t∈U <;> simp [M,O,ht]
  have addF (x : ℝ) : 𝓕⁻ F x = 𝓕⁻ M x + 𝓕⁻ O x := by
    simp only [Real.fourierInv_eq_fourier_neg]
    rw [decomp]
    exact congrFun (VectorFourier.fourierIntegral_add (e := 𝐞) (L := innerₗ ℝ) continuous_fourierChar (by fun_prop) hMi hOi) (-x)
  apply le_trans (windowIntervalEnergy hP S hS (𝓕⁻ M) a ha sqM.1 ?_) sqM.2
  intro p hp x hx
  have HH := gap p hp x hx
  rw [addF] at HH
  linarith [bo x,norm_add_le (𝓕⁻ M x) (𝓕⁻ O x)]
theorem windowFourierCount (hs : Spectral) : ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (S : Finset ℕ) (Y d R T a : ℝ) (k : ℕ), 0 < P → (∀ p ∈ S, p ≤ 2*P) → exp 4 ≤ Y → 0 < d → 0 < R → R ≤ T → 0 ≤ a → let E := K*(sqrt Y)⁻¹*(log Y)^2*log (3+2*π*T); let C := (1+E)^k+1; (∀ p ∈ S, ∀ x ∈ winI P p, a+(2*R*(k*E*(1+E)^k)+2*(C*4/d^2)/T) ≤ ‖𝓕⁻ (winDF Y d k) x‖) → (S.card:ℝ)*(2*winRad P)*a^2 ≤ (2*(4/(2*π*R)^2+E)^k)^2*(5*π/d) := by
  obtain ⟨K,hK,h⟩ := windowSpectralZones hs
  refine ⟨K,hK,?_⟩
  intro P S Y d R T a k hP hS hY hd hR hT ha
  dsimp only
  let E := K*(sqrt Y)⁻¹*(log Y)^2*log (3+2*π*T)
  let C := (1+E)^k+1
  have hTp : 0 < T := hR.trans_le hT
  have E0 : 0 ≤ E := by dsimp [E]; positivity [log_nonneg (by linarith [mul_pos (by positivity : 0 < 2*π) hTp] : 1 ≤ 3+2*π*T)]
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have Z := h Y (2*π*T) (2*π*R) k hY (by positivity) (by positivity)
  have hab (t : ℝ) : |2*π*t| = 2*π*|t| := by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  intro gap
  apply winCutCount hP S hS hd hR hT (by positivity : 0 ≤ 2*(4/(2*π*R)^2+E)^k) ha (F := winDF Y d k) ?_ ?_ ?_ ?_ ?_ gap
  · have c : Continuous (fun t:ℝ => 2*π*t) := by fun_prop
    exact ((((winHatCont Y).comp c).pow k).sub ((winTentCont.comp c).pow k) |>.mul (winTentCont.comp (continuous_const.mul continuous_id))).measurable
  · intro t ht
    have H := Z.1 (2*π*t) (by rw [hab]; gcongr; exact ht.trans hT)
    simpa [winDF,norm_mul] using mul_le_mul H (winTentOne (d*t)) (norm_nonneg _) (by positivity : 0 ≤ k*E*(1+E)^k)
  · intro t ht ht'
    have H := Z.2.1 (2*π*t) (by rw [hab]; gcongr) (by rw [hab]; gcongr)
    simpa [winDF,norm_mul] using mul_le_mul_of_nonneg_right H (norm_nonneg (tent (d*t)))
  · intro t ht
    have hn : t ≠ 0 := by rintro rfl; simp at ht; linarith
    have H := mul_le_mul (Z.2.2 (2*π*t)) (winTentTail (mul_ne_zero hd.ne' hn)) (norm_nonneg _) C0
    calc
      _ ≤ C*(4/(d*t)^2) := by simpa [winDF,norm_mul] using H
      _ = _ := by ring
  · exact ⟨C,C0,fun t => by simpa [winDF,norm_mul] using mul_le_mul_of_nonneg_right (Z.2.2 (2*π*t)) (norm_nonneg (tent (d*t)))⟩
end
end V7
