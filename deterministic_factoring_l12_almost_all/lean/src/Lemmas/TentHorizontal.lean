import Lemmas.TentPoleRemoval
import Lemmas.StripResidueShift
open Complex Filter Set Topology MeasureTheory
namespace V7
private lemma highKernel {z:ℂ} (lo:-1≤z.re) (hi:z.re≤1) (T:ℝ) (ht:0<T) (hz:T/2≤|z.im|) : ‖tentK z‖ ≤ 32/T^2 := by
  have hz0:z≠0 := by intro e;simp [e] at hz;linarith
  have ne1 : ‖cexp z‖ ≤ 3 := by rw [norm_exp];exact (Real.exp_le_exp.mpr hi).trans Real.exp_one_lt_three.le
  have ne2 : ‖cexp (-z)‖ ≤ 3 := by rw [norm_exp];exact (Real.exp_le_exp.mpr (by simp;linarith)).trans Real.exp_one_lt_three.le
  have hn : ‖cexp z+cexp (-z)-2‖≤8 := by have H := norm_sub_le (cexp z+cexp (-z)) (2:ℂ);rw [Complex.norm_two] at H;linarith [norm_add_le (cexp z) (cexp (-z))]
  rw [tentK,ite_eq_right hz0,norm_div,norm_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := hz.trans (abs_im_le_norm z); nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg T), mul_nonneg (show 0≤‖z‖-T/2 by linarith) (show 0≤‖z‖+T/2 by positivity)]
private lemma highTent {q : ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (H : ∀ z:ℂ, 1/2<z.re → (χ≠1 ∨ z≠1) → χ.LFunction z ≠ 0) (hχ : q=1 ∨ χ≠1) {Y t a:ℝ} (hy:1≤Y) (ha:0<a) {z:ℂ} (h1:1/2+a≤z.re) (h2:z.re≤2) (hv:1≤|z.im|) (ht:2*|t|≤|z.im|) : ‖tentF χ Y t z‖ ≤ ((576*q/a^2+1)*Y*32)/|z.im| := by
  let T:=|z.im|
  have hT:1≤T := hv
  have hn:z≠1 := by intro e;simp [e] at hv;linarith
  have hp : ‖(if q=1 then (z-1)⁻¹ else (0:ℂ))‖ ≤ 1 := by
    split_ifs
    · rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))];apply hv.trans;simpa [sub_im] using abs_im_le_norm (z-1)
    · simp
  have hd : ‖-deriv χ.LFunction z/χ.LFunction z‖ ≤ (576*q/a^2+1)*T := by
    have HH:=lStripLogDeriv q χ H hχ z a ha h1 h2 (Or.inr hn)
    have hb := norm_le_norm_sub_add (deriv χ.LFunction z/χ.LFunction z) (-(if q=1 then (z-1)⁻¹ else 0));simp only [sub_neg_eq_add,norm_neg] at hb
    have hlog : Real.log (q*(3+T)) ≤ 4*q*T := (Real.log_le_self (by positivity)).trans (by nlinarith [mul_nonneg (show (0:ℝ)≤q by positivity) (show 0≤T-1 by linarith)])
    dsimp only [T] at hlog ⊢;rw [neg_div,norm_neg];apply (hb.trans (add_le_add HH hp)).trans; rw [add_mul,one_mul];have he : 576*(q:ℝ)/a^2*|z.im|=144*(4*q*|z.im|)/a^2 := by ring
    rw [he];gcongr
  have hpw : ‖(Y:ℂ)^(z-1)‖≤Y := by rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]; simpa using Real.rpow_le_rpow_of_exponent_le hy (show (z-1).re≤1 by simp;linarith)
  have hker : ‖tentK (z-1-t*I)‖ ≤ 32/T^2 := by
    apply highKernel (by simp [sub_re];linarith) (by simp [sub_re];linarith) _ (by linarith)
    simp [sub_im];have h := abs_add_le (z.im-t) t;rw [sub_add_cancel] at h;dsimp [T];linarith
  rw [tentF,tentW,norm_mul,norm_mul];calc
    _ ≤ ((576*q/a^2+1)*T)*(Y*(32/T^2)) := by gcongr
    _ = _ := by dsimp [T];field_simp [show |z.im|≠0 by linarith]

theorem tentHorizontal {q : ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (H : ∀ z:ℂ, 1/2<z.re → (χ≠1 ∨ z≠1) → χ.LFunction z ≠ 0) (hχ:q=1 ∨ χ≠1) {Y t a:ℝ} (hy:1≤Y) (ha:0<a) (hal:1/2+a≤2) {g:ℂ→ℂ} {A:ℂ} (he:∀ z:ℂ, 1/2<z.re → z≠1 → g z = tentF χ Y t z - A/(z-1)) (s:ℝ) (hs:s=1 ∨ s= -1) : Tendsto (fun T => ∫ x in (1/2+a)..2, g (stripPt x (s*T))) atTop (𝓝 0) := by
  let C := (576*(q:ℝ)/a^2+1)*Y*32 + ‖A‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) (h:=fun T:ℝ => (C*T⁻¹)*|2-(1/2+a)|) tendsto_const_nhds
  · simpa using (tendsto_inv_atTop_zero.const_mul C).mul_const |2-(1/2+a)|
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*|t|)] with T hT ht
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx;rw [uIoc_of_le hal] at hx
    let z := stripPt x (s*T)
    have xr:z.re=x := by simp [z,stripPt]
    have vi:|z.im|=T := by rcases hs with rfl|rfl <;> simp [z,stripPt,abs_of_nonneg (by linarith : 0≤T)]
    have nz:z≠1 := by intro e;rw [e] at vi;norm_num at vi;linarith
    have ff:=highTent χ H hχ (t:=t) hy ha (z:=z) (by rw [xr];exact hx.1.le) (by rw [xr];exact hx.2) (by rwa [vi]) (by rwa [vi])
    have nn:T≤‖z-1‖ := by rw [←vi]; simpa [sub_im] using abs_im_le_norm (z-1)
    change ‖g z‖ ≤ _;rw [he z (by rw [xr];linarith [hx.1]) nz]; apply (norm_sub_le _ _).trans
    rw [vi] at ff;rw [norm_div];dsimp [C];rw [add_mul];simp only [←div_eq_mul_inv];exact add_le_add ff (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) nn)
end V7
