import Lemmas.WindowBadAtomBound
import Lemmas.WindowFourierCount
open MeasureTheory Real FourierTransform Complex Set
open scoped Real FourierTransform
namespace V7
noncomputable section
open private triLaplace from Lemmas.TriangularMellin
open private tentPhi from Lemmas.PrimeTent
lemma winTriFourier : 𝓕 (fun u : ℝ => (triangle u:ℂ)) = fun t : ℝ => tent (2*π*t) := by
  have hi : Integrable (fun u : ℝ => (triangle u:ℂ)) := (winTriCont.integrable_of_hasCompactSupport winTriCompact).ofReal
  have cf : Continuous (𝓕 (fun u : ℝ => (triangle u:ℂ))) := VectorFourier.fourierIntegral_continuous continuous_fourierChar (L := innerₗ ℝ) (by fun_prop) hi
  have cg : Continuous (fun t:ℝ => tent (2*π*t)) := winTentCont.comp (continuous_const.mul continuous_id)
  apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) cf cg
  intro t ht
  have h0 : t ≠ 0 := ht
  let w : ℂ := -((2*π*t:ℝ):ℂ)*I
  have hw : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr (mul_ne_zero (by positivity) h0))) I_ne_zero
  change 𝓕 (fun u : ℝ => (triangle u:ℂ)) t = tent (2*π*t)
  rw [←tentPhi,Real.fourier_eq']
  change _ = tentK w
  rw [←triLaplace w hw]
  apply integral_congr_ae; filter_upwards with u
  simp only [smul_eq_mul,Real.inner_apply,w]; push_cast; ring_nf
lemma winRefFourier (k : ℕ) (t : ℝ) : 𝓕 (fun x : ℝ => (winRef k x:ℂ)) t = (tent (2*π*t))^(k+1) := by
  induction k with
  | zero => simpa [winRef] using congrFun winTriFourier t
  | succ k ih =>
    let A := fun u : ℝ => (triangle u:ℂ)
    let B := fun u : ℝ => (winRef k u:ℂ)
    have he : (fun x:ℝ => (winRef (k+1) x:ℂ)) = convolution A B (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x; change ((∫ t, triangle t*winRef k (x-t):ℝ):ℂ) = ∫ t, A t*B (x-t)
      calc
        _ = ∫ t:ℝ, ((triangle t*winRef k (x-t):ℝ):ℂ) := (integral_ofReal (𝕜 := ℂ) (μ:=volume) (f := fun t:ℝ => triangle t*winRef k (x-t))).symm
        _ = _ := by simp [A,B]
    have hA : Integrable A := (winTriCont.integrable_of_hasCompactSupport winTriCompact).ofReal
    have hB : Integrable B := ((winRefRegular k).1.integrable_of_hasCompactSupport (winRefRegular k).2.1).ofReal
    rw [he, Real.fourier_mul_convolution_eq hA hB]
    change 𝓕 (fun x:ℝ => (triangle x:ℂ)) t * 𝓕 (fun x:ℝ => (winRef k x:ℂ)) t = _
    rw [winTriFourier,ih,pow_succ _ (k+1),mul_comm]
lemma winKFourier {d : ℝ} (hd : 0 < d) (t : ℝ) : 𝓕 (fun x:ℝ => (winK d x:ℂ)) t = tent (2*π*(d*t)) := by
  rw [←congrFun winTriFourier (d*t), Real.fourier_eq',Real.fourier_eq']
  let F := fun u : ℝ => Complex.exp (((-2*π*inner ℝ u (d*t)):ℝ)*I) * (triangle u:ℂ)
  have he (v:ℝ) : Complex.exp (((-2*π*inner ℝ v t):ℝ)*I) • (winK d v:ℂ) = F (d⁻¹*v) * ((d:ℂ)⁻¹) := by
    have he2 : inner ℝ (d⁻¹*v) (d*t) = inner ℝ v t := by simp; field_simp
    simp only [F,he2,smul_eq_mul,winK,div_eq_mul_inv,mul_assoc]; rw [mul_comm v d⁻¹]; push_cast; rfl
  simp_rw [he]
  rw [integral_mul_const,Measure.integral_comp_mul_left F d⁻¹]
  simp [abs_of_pos hd,F,Complex.real_smul,smul_eq_mul,mul_right_comm,hd.ne']
theorem windowPhysicalFourier {d : ℝ} (hd : 0 < d) (k : ℕ) (t : ℝ) : 𝓕 (convolution (fun x:ℝ => (winK d x:ℂ)) (fun x:ℝ => (winRef k x:ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume) t = (tent (2*π*t))^(k+1)*tent ((2*π*d)*t) := by
  have hK : Integrable (fun x:ℝ => (winK d x:ℂ)) := (((integrable_comp_div_iff triangle hd.ne').mpr (winTriCont.integrable_of_hasCompactSupport winTriCompact)).div_const d).ofReal
  have hR : Integrable (fun x:ℝ => (winRef k x:ℂ)) := ((winRefRegular k).1.integrable_of_hasCompactSupport (winRefRegular k).2.1).ofReal
  exact (Real.fourier_mul_convolution_eq hK hR t).trans (by rw [winKFourier hd,winRefFourier]; ring_nf)
end
end V7
