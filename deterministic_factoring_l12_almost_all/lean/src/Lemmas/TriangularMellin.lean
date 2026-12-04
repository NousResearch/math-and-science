import Lemmas.TentKernelDecay
open Complex MeasureTheory Set
namespace V7
noncomputable section
def triangle (u : ℝ) : ℝ := max 0 (1-|u|)
private theorem triLaplace (z : ℂ) (hz : z ≠ 0) : (∫ u : ℝ, (triangle u:ℂ)*cexp (z*u)) = tentK z := by
  let f (u : ℝ) := (triangle u:ℂ)*cexp (z*u)
  have supp (u : ℝ) (hu : u ∉ Ioc (-1 : ℝ) 1) : f u = 0 := by
    have H : 1 ≤ |u| := by by_contra! h; exact hu ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    simp [f,triangle,max_eq_left (show 1-|u| ≤ 0 by linarith)]
  have splitI : (∫ u, f u) = (∫ u in (-1:ℝ)..0, f u)+(∫ u in (0:ℝ)..1, f u) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero supp,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    apply (intervalIntegral.integral_add_adjacent_intervals _ _).symm <;> apply Continuous.intervalIntegrable <;> dsimp [f,triangle] <;> fun_prop
  have intLin (a b : ℝ) (c : ℂ) : (∫ u in a..b, (1+c*(u:ℂ))*cexp (z*u)) = (cexp (z*b)*((1+c*b)/z-c/z^2)) - (cexp (z*a)*((1+c*a)/z-c/z^2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have hu : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 u := by exact_mod_cast (hasDerivAt_id u).ofReal_comp
      have H := (hu.const_mul z).cexp.mul (((hu.const_mul c).const_add 1).div_const z |>.sub_const (c/z^2))
      convert H using 1; field_simp [hz]; ring
    · apply Continuous.intervalIntegrable;fun_prop
  have left : (∫ u in (-1:ℝ)..0, f u) = ∫ u in (-1:ℝ)..0, (1+1*(u:ℂ))*cexp (z*u) := by
    apply intervalIntegral.integral_congr; intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [f,triangle];rw [abs_of_nonpos hu.2,max_eq_right (by linarith [hu.1])];push_cast;ring
  have right : (∫ u in (0:ℝ)..1, f u) = ∫ u in (0:ℝ)..1, (1+(-1)*(u:ℂ))*cexp (z*u) := by
    apply intervalIntegral.integral_congr;intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [f,triangle];rw [abs_of_nonneg hu.1,max_eq_right (by linarith [hu.2])];push_cast;ring
  change (∫ u, f u) = _
  rw [splitI,left,right,intLin,intLin,tentK,ite_eq_right hz];push_cast; simp only [mul_zero, exp_zero, mul_one, mul_neg,one_mul];field_simp [hz];ring

def modTent (t x : ℝ) : ℂ := triangle (Real.log x)*cexp (-I*t*(Real.log x:ℂ))
private theorem logSubst (s : ℂ) (t u : ℝ) : Real.exp u • ((Real.exp u : ℂ)^(s-1) • modTent t (Real.exp u)) = (triangle u:ℂ)*cexp ((s-t*I)*u) := by
  rw [real_smul, smul_eq_mul, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'), ←ofReal_log (Real.exp_pos u).le,Real.log_exp, ofReal_exp, modTent,Real.log_exp]
  calc _ = (triangle u:ℂ)*(cexp u*cexp (↑u*(s-1))*cexp (-I*t*u)) := by ring
       _ = _ := by rw [←exp_add,←exp_add]; congr 2; ring
private theorem kline (t v : ℝ) : mellin (modTent t) ((1:ℂ)+v*I) = tentK (1+v*I-t*I) := by
  rw [mellin,←integral_comp_exp];simp_rw [logSubst]; apply triLaplace;intro e;have H:= congrArg re e;norm_num at H
private theorem major (t : ℝ) : Integrable (fun v : ℝ => tentK (1+v*I-t*I)) := by
  let z (v:ℝ) : ℂ := 1+v*I-t*I
  have hz (v) : z v≠0 := by intro e;have H:=congrArg re e;norm_num [z] at H
  have hn (v) : ‖tentK (z v)‖ ≤ 256/(1+|v-t|)^2 := by
    have eq : tentK (z v)=tentK (-z v) := by simp [tentK,hz,add_comm]
    rw [eq]; convert tentKDecay (-z v) (by simp [z]) (by norm_num [z]) using 1; simp [z,abs_sub_comm]
  have hi : Integrable (fun v : ℝ => (1+|v|)^(-(2:ℝ))) := by simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num))
  apply ((hi.comp_sub_right t).const_mul 256).mono'
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun v => tentK (z v))
    simp only [tentK,ite_eq_right (hz _)]; dsimp [z]; fun_prop (disch:=intro v; exact pow_ne_zero 2 (hz v))
  · filter_upwards with v; simpa [Real.rpow_neg (by positivity : 0≤1+|v-t|),div_eq_mul_inv] using hn v

theorem triangularMellin (t x : ℝ) (hx : 0<x) : mellinInv 1 (fun s => tentK (s-t*I)) x = modTent t x := by
  have H := mellinInv_mellin_eq 1 (modTent t) hx (by
    unfold MellinConvergent; rw [←integrable_comp_exp];simp_rw [logSubst]
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [triangle];fun_prop
    · apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-1:ℝ) 1) isCompact_Icc
      intro u hu;by_contra h; have hn : 1≤|u| := by by_contra! hh;exact h ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩
      apply hu; simp [triangle,max_eq_left (show 1-|u|≤0 by linarith)] ) (by
    unfold VerticalIntegrable;simpa only [ofReal_one,kline] using (show Integrable (fun v : ℝ => tentK (1+v*I-t*I)) from major t)) (by unfold modTent triangle;fun_prop (disch:=exact hx.ne'))
  simpa only [mellinInv,ofReal_one,kline] using H
end
end V7
