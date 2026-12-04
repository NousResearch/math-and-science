import Lemmas.TentRightLine
open Complex Filter Topology MeasureTheory
namespace V7
theorem tentRightIntegr {q : ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {Y t:ℝ} (hY:0<Y) : Integrable (tentRight χ Y t) := by
  let b := (fun n : ℕ => χ (n:ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ))
  let C := (∑' n, ‖LSeries.term b 2 n‖)*Y
  have hs (v:ℝ) : 1<(rightS v+1).re := by norm_num [rightS]
  let f (v:ℝ) := -deriv χ.LFunction (rightS v+1)/χ.LFunction (rightS v+1)*(Y:ℂ)^(rightS v)
  have hf (v:ℝ) : ‖f v‖ ≤ C := by
    dsimp [f,C];rw [χ.deriv_LFunction_eq_deriv_LSeries (hs v),χ.LFunction_eq_LSeries (hs v),←χ.LSeries_twist_vonMangoldt_eq (hs v),norm_mul,norm_cpow_eq_rpow_re_of_pos hY]
    simp only [rightS,add_re,one_re,mul_I_re,ofReal_im,neg_zero,add_zero,Real.rpow_one]
    apply mul_le_mul_of_nonneg_right _ hY.le
    apply (norm_tsum_le_tsum_norm ((χ.LSeriesSummable_twist_vonMangoldt (hs v)).norm)).trans_eq
    apply tsum_congr; intro n; rw [LSeries.norm_term_eq,LSeries.norm_term_eq];norm_num [b,rightS]
  have me : Measurable f := by
    let s (v:ℝ):ℂ := rightS v+1
    have sc : Continuous s := by dsimp [s,rightS];fun_prop
    have hL : DifferentiableOn ℂ χ.LFunction {z|z≠1} := fun z hz => (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
    have an (v:ℝ) : AnalyticAt ℂ χ.LFunction (s v) := hL.analyticAt (isOpen_ne.mem_nhds (show rightS v+1 ≠1 by intro e;have H:=hs v;rw [e] at H;norm_num at H))
    have cD : Continuous (fun v => deriv χ.LFunction (s v)) := continuous_iff_continuousAt.mpr (fun x => (an x).deriv.continuousAt.comp sc.continuousAt)
    have cL : Continuous (fun v => χ.LFunction (s v)) := continuous_iff_continuousAt.mpr (fun x => (an x).continuousAt.comp sc.continuousAt)
    exact (cD.neg.measurable.div cL.measurable).mul (by unfold rightS;fun_prop)
  exact (rightKernelInt t).bdd_mul me.aestronglyMeasurable (Eventually.of_forall hf)
end V7
