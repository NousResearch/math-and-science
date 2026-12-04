import Lemmas.TentKernelDecay
open Complex MeasureTheory Set Filter Topology
namespace V7
noncomputable def shiftedS (Y v : ℝ) : ℂ := ((1/2 + (Real.log Y)⁻¹ : ℝ):ℂ) + v*I
noncomputable def tentLeft {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y t v : ℝ) : ℂ := let s := shiftedS Y v; (-deriv χ.LFunction s / χ.LFunction s)*(Y:ℂ)^(s-1)*tentK (s-1-t*I)
theorem tentVertical : ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (∀ z : ℂ, 1/2<z.re → (χ≠1 ∨ z≠1) → χ.LFunction z ≠ 0) → (q=1 ∨ χ≠1) → ∀ Y t : ℝ, Real.exp 4 ≤ Y → Integrable (tentLeft χ Y t) ∧ ‖∫ v, tentLeft χ Y t v‖ ≤ K*(Real.sqrt Y)⁻¹*(Real.log Y)^2*Real.log (q*(3+|t|)) := by
  let g (x:ℝ) := (1+|x|)^(-(3/2):ℝ)
  have gi : Integrable g := by simpa [g,Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by norm_num))
  refine ⟨145*3*256*3*(1+∫ x, g x), by have h : 0 ≤ ∫ x, g x := integral_nonneg (fun x => by dsimp [g]; positivity); positivity, ?_⟩
  intro q _ χ H hχ Y t hY
  have hl : 4 ≤ Real.log Y := by simpa using Real.log_le_log (Real.exp_pos _) hY
  have hY' : 0 < Y := (Real.exp_pos _).trans_le hY
  have ha : 0 < (Real.log Y)⁻¹ := by positivity
  have hb : (Real.log Y)⁻¹ ≤ 1/4 := by rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let s := shiftedS Y
  have sr (v) : (s v).re = 1/2+(Real.log Y)⁻¹ := by simp [s,shiftedS]
  have si (v) : (s v).im = v := by simp [s,shiftedS]
  have hn (v) : s v ≠ 1 := by intro e; have h := sr v; rw [e,one_re] at h; linarith
  have hsq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlog (v:ℝ) : 1 ≤ Real.log (q*(3+|v|)) := by rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos _); have h := le_mul_of_one_le_left (show 0≤3+|v| by positivity) hsq; linarith [Real.exp_one_lt_three,abs_nonneg v]
  have hpow (v) : ‖(Y:ℂ)^(s v-1)‖ ≤ 3*(Real.sqrt Y)⁻¹ := by
    rw [norm_cpow_eq_rpow_re_of_pos hY',sub_re,one_re,sr,show 1/2+(Real.log Y)⁻¹-1 = (-(1/2):ℝ)+(Real.log Y)⁻¹ by ring,Real.rpow_add hY', Real.rpow_neg hY'.le, ← Real.sqrt_eq_rpow,Real.rpow_def_of_pos hY']
    rw [mul_inv_cancel₀ (by linarith : Real.log Y≠0)]; linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (inv_nonneg.mpr (Real.sqrt_nonneg Y))]
  have hds (v) : ‖-deriv χ.LFunction (s v)/χ.LFunction (s v)‖ ≤ 145*Real.log (q*(3+|v|))*(Real.log Y)^2 := by
    have h := lStripLogDeriv q χ H hχ (s v) _ ha (by rw [sr]) (by rw [sr]; linarith) (Or.inr (hn v))
    rw [si,inv_pow,div_inv_eq_mul] at h
    have hdist : 1/4 ≤ ‖s v-1‖ := by have h1 := abs_re_le_norm (s v-1); rw [sub_re,one_re,sr] at h1; linarith [neg_abs_le (1/2+(Real.log Y)⁻¹-1)]
    have hp : ‖(if q=1 then (s v-1)⁻¹ else (0:ℂ))‖ ≤ 4 := by
      split_ifs
      · rw [norm_inv,inv_eq_one_div]; apply (div_le_iff₀ (by linarith : 0 < ‖s v-1‖)).mpr; linarith
      · norm_num
    rw [neg_div,norm_neg]; have hh := norm_le_norm_sub_add (deriv χ.LFunction (s v)/χ.LFunction (s v)) (-(if q=1 then (s v-1)⁻¹ else 0)); simp only [sub_neg_eq_add,norm_neg] at hh
    have h16 : 16 ≤ Real.log Y ^2 := by nlinarith [sq_nonneg (Real.log Y-4)]
    nlinarith [mul_le_mul_of_nonneg_right (hlog v) (sq_nonneg (Real.log Y))]
  let C := 145*3*256*3*(Real.sqrt Y)⁻¹*(Real.log Y)^2*Real.log (q*(3+|t|))
  have hbnd (v) : ‖tentLeft χ Y t v‖ ≤ C*g (v-t) := by
    have hk := tentKDecay (s v-1-t*I) (by simp [sr,sub_re]; linarith) (by simp [sr,sub_re]; linarith)
    simp [sub_im,si] at hk
    change ‖(-deriv χ.LFunction (s v)/χ.LFunction (s v))*(Y:ℂ)^(s v-1)*tentK (s v-1-t*I)‖ ≤ _
    rw [norm_mul,norm_mul]
    calc _ ≤ (145*Real.log (q*(3+|v|))*(Real.log Y)^2)*(3*(Real.sqrt Y)⁻¹)*(256/(1+|v-t|)^2) := mul_le_mul (mul_le_mul (hds v) (hpow v) (norm_nonneg _) ((norm_nonneg _).trans (hds v))) hk (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hds v)) ((norm_nonneg _).trans (hpow v)))
         _ = (145*3*256*(Real.sqrt Y)⁻¹*(Real.log Y)^2)*(Real.log (q*(3+|v|))/(1+|v-t|)^2) := by ring
         _ ≤ _ := by dsimp [C,g]; convert mul_le_mul_of_nonneg_left (tentLogWeight q t v) (show 0 ≤ 145*3*256*(Real.sqrt Y)⁻¹*(Real.log Y)^2 by positivity) using 1; ring
  have hme : AEStronglyMeasurable (tentLeft χ Y t) volume := by
    have hs : Continuous s := by change Continuous (fun v : ℝ => ((1/2 + (Real.log Y)⁻¹ : ℝ):ℂ) + v*I); fun_prop
    have hL : DifferentiableOn ℂ χ.LFunction {z | z≠1} := fun z hz => (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
    have hL' (v) : AnalyticAt ℂ χ.LFunction (s v) := hL.analyticAt (isOpen_ne.mem_nhds (hn v))
    have hC : Continuous (fun v => χ.LFunction (s v)) := continuous_iff_continuousAt.mpr (fun x => (hL' x).continuousAt.comp hs.continuousAt)
    have hD : Continuous (fun v => deriv χ.LFunction (s v)) := continuous_iff_continuousAt.mpr (fun x => (hL' x).deriv.continuousAt.comp hs.continuousAt)
    have hK : Measurable tentK := by unfold tentK; apply Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const; fun_prop
    have hM : Measurable (fun v => (-deriv χ.LFunction (s v)/χ.LFunction (s v))*(Y:ℂ)^(s v-1)*tentK (s v-1-t*I)) := by
      apply Measurable.mul _ (hK.comp (by fun_prop)); apply Measurable.mul ((hD.measurable.neg).div hC.measurable); fun_prop
    exact hM.aestronglyMeasurable
  have hi := (gi.comp_sub_right t).const_mul C
  refine ⟨hi.mono' hme (Eventually.of_forall hbnd), (norm_integral_le_of_norm_le hi (Eventually.of_forall hbnd)).trans ?_⟩
  rw [integral_const_mul]; have he : (∫ v, g (v-t)) = ∫ v, g v := by simpa [sub_eq_add_neg] using (integral_add_right_eq_self (μ:=volume) g (-t))
  rw [he]; dsimp [C]; nlinarith [mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg Y)) (mul_nonneg (sq_nonneg (Real.log Y)) (by linarith [hlog t] : 0 ≤ Real.log (q*(3+|t|))))]
end V7
