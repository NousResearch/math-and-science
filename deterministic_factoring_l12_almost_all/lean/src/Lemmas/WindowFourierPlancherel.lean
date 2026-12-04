import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Real Set MeasureTheory FourierTransform Complex
open scoped Real FourierTransform
namespace V7
private lemma swapFourier {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) : (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (e := 𝐞) continuous_fourierChar (by fun_prop) hf hg
  have hs : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext (fun x => LinearMap.ext (fun y => real_inner_comm x y))
  rw [hs] at H
  exact H
private lemma winFourierAE {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : (𝓕 f : ℝ→ℂ) =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let F := h2.toLp f
  let G := 𝓕 F
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous continuous_fourierChar (L := innerₗ ℝ) (by fun_prop) h1
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable ((Lp.memLp G).locallyIntegrable (by norm_num))
  intro u hu hcu
  let g : SchwartzMap ℝ ℂ := (hcu.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu)
  have he := congrArg (fun (T : TemperedDistribution ℝ ℂ) => T g) (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] at he
  have ha : (∫ x, (𝓕 g) x * f x) = ∫ x, (𝓕 g) x * F x := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [←hx]
  calc
    (∫ x, u x • 𝓕 f x) = ∫ x, 𝓕 f x * g x := by apply integral_congr_ae; filter_upwards with x; rw [Complex.real_smul,mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 (g:ℝ→ℂ) x := swapFourier h1 g.integrable
    _ = ∫ x, (𝓕 g) x * f x := by simp only [SchwartzMap.fourier_coe,mul_comm]
    _ = _ := ha
    _ = _ := he
    _ = (∫ x, u x • G x) := by rfl
private lemma winLpIntegral (F : Lp ℂ 2 (volume : Measure ℝ)) : (∫ x, ‖F x‖^2) = ‖F‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) F F
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm
theorem windowFourierPlancherel {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 ∧ (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have ha := winFourierAE h1 h2
  let F := h2.toLp f
  have hg := Lp.memLp (𝓕 F)
  refine ⟨hg.ae_eq ha.symm,?_⟩
  calc
    _ = ∫ x, ‖(𝓕 F) x‖^2 := integral_congr_ae (ha.mono fun _ h => by rw [h])
    _ = ‖𝓕 F‖^2 := winLpIntegral _
    _ = ‖F‖^2 := by rw [Lp.norm_fourier_eq]
    _ = _ := (winLpIntegral F).symm.trans (integral_congr_ae (h2.coeFn_toLp.mono fun _ h => by rw [←h]))
end V7
