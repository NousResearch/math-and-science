import Lemmas.TriangularMellin
import Lemmas.TentPowerRemoval
open Complex MeasureTheory
namespace V7
noncomputable section
def rightS (v : ℝ) : ℂ := 1+v*I
def tentRight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y t v : ℝ) : ℂ := let w := rightS v; (-deriv χ.LFunction (w+1) / χ.LFunction (w+1))*(Y:ℂ)^w*tentK (w-t*I)
private def B {q:ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ := (fun n : ℕ => χ (n:ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ))
theorem rightKernelInt (t:ℝ) : Integrable (fun v => tentK (rightS v-t*I)) := by
  let z (v:ℝ) := rightS v-t*I
  have hz (v) : z v≠0 := by intro e;have H:=congrArg re e;norm_num [z,rightS] at H
  have hn (v) : ‖tentK (z v)‖ ≤ 256/(1+|v-t|)^2 := by
    have eq : tentK (z v)=tentK (-z v) := by simp [tentK,hz,add_comm]
    rw [eq]; convert tentKDecay (-z v) (by simp [z,rightS]) (by norm_num [z,rightS]) using 1; simp [z,rightS,abs_sub_comm]
  have hi : Integrable (fun v : ℝ => (1+|v|)^(-(2:ℝ))) := by simpa [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num))
  apply ((hi.comp_sub_right t).const_mul 256).mono'
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun v => tentK (z v))
    simp only [tentK,ite_eq_right (hz _)]; dsimp [z,rightS]; fun_prop (disch:=intro v; exact pow_ne_zero 2 (hz v))
  · filter_upwards with v; simpa [Real.rpow_neg (by positivity : 0≤1+|v-t|),div_eq_mul_inv] using hn v
private theorem expandTerm {q : ℕ} (χ : DirichletCharacter ℂ q) {Y:ℝ} (hy:0<Y) {n:ℕ} (hn:n≠0) (v:ℝ) : LSeries.term (B χ) (rightS v+1) n*(Y:ℂ)^(rightS v) = ((B χ n)/(n:ℂ)) * (((n:ℝ)/Y : ℝ):ℂ)^(-rightS v) := by
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
  have hY' : (Y:ℂ)≠0 := by exact_mod_cast hy.ne'
  have ed := div_cpow_ofReal_nonneg (Nat.cast_nonneg (α:=ℝ) n) hy.le (rightS v)
  rw [ofReal_natCast] at ed
  rw [LSeries.term,ite_eq_right hn,cpow_add _ _ hn', cpow_one, ofReal_div,ofReal_natCast,cpow_neg,ed]
  field_simp [cpow_def_of_ne_zero hn',cpow_def_of_ne_zero hY']
private theorem termNorm {q : ℕ} (χ : DirichletCharacter ℂ q) {Y:ℝ} (hy:0<Y) (n:ℕ) (v:ℝ) : ‖LSeries.term (B χ) (rightS v+1) n*(Y:ℂ)^(rightS v)‖ = ‖LSeries.term (B χ) 2 n‖*Y := by
  rw [norm_mul,LSeries.norm_term_eq,LSeries.norm_term_eq,norm_cpow_eq_rpow_re_of_pos hy];norm_num [rightS]
private theorem dirInter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y t:ℝ) (hy:0<Y) :
  (∫ v, tentRight χ Y t v) = ∑' n, ∫ v:ℝ, LSeries.term (B χ) (rightS v+1) n*(Y:ℂ)^rightS v*tentK (rightS v-t*I) := by
  let a (n : ℕ) (v:ℝ) := LSeries.term (B χ) (rightS v+1) n*(Y:ℂ)^rightS v
  let k (v:ℝ) := tentK (rightS v-t*I)
  have hi : Integrable k := rightKernelInt t
  have sm : Summable (LSeries.term (B χ) 2) := χ.LSeriesSummable_twist_vonMangoldt (s:=2) (by norm_num)
  have he (v:ℝ) : (∑' n, a n v*k v) = tentRight χ Y t v := by
    dsimp only [a,k,tentRight];rw [tsum_mul_right,tsum_mul_right]
    have hs : 1 < (rightS v+1).re := by norm_num [rightS]
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs,χ.LFunction_eq_LSeries hs,←χ.LSeries_twist_vonMangoldt_eq hs];rfl
  have meas (n : ℕ) : Continuous (a n) := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [a,LSeries.term,continuous_const]
    have hd : ((n:ℝ)/Y:ℝ)≠0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) hy.ne'
    have hdc : (((n:ℝ)/Y:ℝ):ℂ)≠0 := by exact_mod_cast hd
    simp only [a,expandTerm χ hy hn]
    exact continuous_const.mul ((show Continuous (fun v => -rightS v) by unfold rightS;fun_prop).const_cpow (Or.inl hdc))
  have hin (n : ℕ) : Integrable (fun v => a n v * k v) := hi.bdd_mul (meas n).aestronglyMeasurable (Filter.Eventually.of_forall (fun v => (termNorm χ hy n v).le))
  have summ : Summable (fun n => ∫ v, ‖a n v*k v‖) := by
    have eq (n) : (∫ v, ‖a n v*k v‖) = ‖LSeries.term (B χ) 2 n‖*Y*(∫ v, ‖k v‖) := by simp only [norm_mul, show ∀ v, ‖a n v‖ = ‖LSeries.term (B χ) 2 n‖*Y from termNorm χ hy n,integral_const_mul]
    simpa only [eq] using (sm.norm.mul_right Y).mul_right (∫ v, ‖k v‖)
  simpa only [he] using (integral_tsum_of_summable_integral_norm hin summ).symm

theorem tentRightLine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y t:ℝ) (hy:0<Y) : mangoldtTent χ Y t = (((2*Real.pi)⁻¹:ℝ):ℂ) * ∫ v, tentRight χ Y t v := by
  let C : ℂ := ((2*Real.pi)⁻¹:ℝ)
  have each (n : ℕ) : C*(∫ v:ℝ, LSeries.term (B χ) (rightS v+1) n*(Y:ℂ)^rightS v*tentK (rightS v-t*I)) = tentMass ArithmeticFunction.vonMangoldt χ Y t n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [LSeries.term,tentMass]
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have H := triangularMellin t ((n:ℝ)/Y) (by positivity)
    change ((1/(2*Real.pi):ℝ) • ∫ v:ℝ, (((n:ℝ)/Y:ℝ):ℂ)^(-rightS v) * tentK (rightS v-t*I)) = _ at H
    simp only [one_div,real_smul] at H
    simp_rw [expandTerm χ hy hn, mul_assoc (B χ n / n), integral_const_mul]
    rw [mul_left_comm C (B χ n / n), show C = (((2*Real.pi)⁻¹:ℝ):ℂ) from rfl, H]
    unfold modTent triangle tentMass B;push_cast; simp only [Pi.mul_apply];ring
  rw [dirInter χ Y t hy,←tsum_mul_left]; change _ = ∑' n, C*_
  simp_rw [each]
  symm;apply tsum_eq_sum;intro n hn
  have he := Nat.le_ceil (Real.exp 1*Y)
  have hn0 : ⌈Real.exp 1*Y⌉₊ < n := by simpa using hn
  have hn1 : Real.exp 1*Y < (n:ℝ) := he.trans_lt (by exact_mod_cast hn0)
  have hratio := (lt_div_iff₀ hy).mpr hn1
  have hp : 0 < (n:ℝ)/Y := (Real.exp_pos _).trans hratio
  have hl := (Real.lt_log_iff_exp_lt hp).mpr hratio
  have ht : max 0 (1-|Real.log ((n:ℝ)/Y)|) = 0 := max_eq_left (by linarith [le_abs_self (Real.log ((n:ℝ)/Y))])
  simp [tentMass,ht]
end
end V7
