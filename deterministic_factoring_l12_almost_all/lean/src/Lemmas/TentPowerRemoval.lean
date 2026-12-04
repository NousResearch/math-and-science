import Mathlib
open Real
namespace V7
noncomputable section
private def wig (Y : ℝ) (n : ℕ) := max 0 (1-|log (n/Y)|)
noncomputable def tentMass (g : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (Y t : ℝ) (n : ℕ) := ((g n / n * max 0 (1-|log (n/Y)|) : ℝ):ℂ)*χ (n:ZMod q)*Complex.exp (-Complex.I*t*(log (n/Y):ℂ))
noncomputable def mangoldtTent {q : ℕ} (χ : DirichletCharacter ℂ q) (Y t : ℝ) : ℂ := ∑ n ∈ Finset.range (⌈exp 1*Y⌉₊+1), tentMass ArithmeticFunction.vonMangoldt χ Y t n
noncomputable def oddPrimeTent {q : ℕ} (χ : DirichletCharacter ℂ q) (Y t : ℝ) : ℂ := ∑ n ∈ (Finset.range (⌈exp 1*Y⌉₊+1)).filter (fun n => n.Prime ∧ Odd n), tentMass (fun r => log r) χ Y t n
private theorem weightBound {Y : ℝ} (hY : exp 4 ≤ Y) (n : ℕ) (hn : 0<n) (hw : wig Y n ≠ 0) : Y/3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ exp 1*Y := by
  have hy : 0<Y := (exp_pos _).trans_le hY
  have h : 0 < 1-|log (n/Y)| := by by_contra! h; exact hw (max_eq_left h)
  have ab := abs_lt.mp (show |log (n/Y)|<1 by linarith)
  have hpos : 0<(n:ℝ)/Y := by positivity
  have e := (lt_log_iff_exp_lt hpos).mp ab.1
  rw [exp_neg, inv_eq_one_div, div_lt_div_iff₀ (exp_pos _) hy] at e
  have ef := (div_lt_iff₀ hy).mp ((log_lt_iff_lt_exp hpos).mp ab.2)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (Nat.cast_nonneg (α:=ℝ) n)],ef.le⟩

theorem tentPowerRemoval {q : ℕ} (χ : DirichletCharacter ℂ q) (Y t : ℝ) (hY : exp 4 ≤ Y) : ‖oddPrimeTent χ Y t - mangoldtTent χ Y t‖ ≤ 24*(sqrt Y)⁻¹*log Y := by
  classical
  let R := Finset.range (⌈exp 1*Y⌉₊+1)
  let U := (Finset.Ioc 0 ⌊exp 1*Y⌋₊).filter (fun n => ¬n.Prime)
  let L := ArithmeticFunction.vonMangoldt
  let delta (n : ℕ) : ℂ := (if n.Prime ∧ Odd n then tentMass (fun r => log r) χ Y t n else 0) - tentMass L χ Y t n
  have diff : oddPrimeTent χ Y t - mangoldtTent χ Y t = ∑ n ∈ R,delta n := by simp only [oddPrimeTent,mangoldtTent,Finset.sum_filter,delta, Finset.sum_sub_distrib,L,R]
  have hy := (exp_pos 4).trans_le hY
  have hlog : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) hY
  have Y6 : 6<Y := by have H := pow_div_factorial_le_exp 4 (by norm_num) 2; norm_num at H; linarith
  have bound (n : ℕ) : ‖delta n‖ ≤ if n∈U then (3/Y)*L n else 0 := by
    have hl : 0 ≤ L n := ArithmeticFunction.vonMangoldt_nonneg
    have hr : 0 ≤ (if n∈U then (3/Y)*L n else 0) := by split <;> positivity
    by_cases hw : wig Y n=0
    · apply le_trans _ hr
      change max 0 (1-|log (n/Y)|)=0 at hw
      simp [delta,tentMass,hw]
    by_cases hn : n=0
    · subst n; simp [delta,tentMass]
    obtain ⟨hnl,hnu⟩ := weightBound hY n (Nat.pos_of_ne_zero hn) hw
    by_cases hp : n.Prime
    · have hodd : Odd n := by rcases hp.eq_two_or_odd with h|h; subst n;norm_num at hnl;linarith; exact Nat.odd_iff.mpr h
      simpa [delta,hp,hodd,tentMass,L,ArithmeticFunction.vonMangoldt_apply_prime hp] using hr
    have hmem : n∈U := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn,Nat.le_floor hnu⟩,hp⟩
    rw [ite_eq_left hmem]
    have he : ‖Complex.exp (-Complex.I*t*(log (n/Y):ℂ))‖ = 1 := by rw [Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]
    have hw1 : max 0 (1-|log (n/Y)|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg (log (n/Y))])
    have hc : ‖χ (n:ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hz : L n / (n:ℝ) ≤ (3/Y)*L n := by field_simp [hy.ne',hn0.ne']; nlinarith [mul_nonneg hl (show 0≤3*(n:ℝ)-Y by linarith)]
    simp only [delta, hp, false_and, ite_false, zero_sub, norm_neg, tentMass, norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_right (by positivity) hc).trans ((mul_le_of_le_one_right (by positivity) hw1).trans hz)
  have sumU : (∑ n ∈ R, if n∈U then (3/Y)*L n else 0) ≤ (3/Y)*(Chebyshev.psi (exp 1*Y)-Chebyshev.theta (exp 1*Y)) := by
    rw [←Finset.sum_filter,Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (t:=U) _ (by intros;exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg)
    exact fun n hn => (Finset.mem_filter.mp hn).2
  have hxy : 1 ≤ exp 1*Y := by have H := exp_one_gt_d9; nlinarith [mul_le_mul_of_nonneg_right (show 1≤exp 1 by linarith) hy.le]
  have es : sqrt (exp 1) ≤ 2 := by apply (sqrt_le_iff).mpr;constructor <;> linarith [exp_one_lt_three]
  have hs0 := sqrt_pos.2 hy
  rw [diff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => bound n)).trans (sumU.trans ?_))
  refine (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hxy) (by positivity : 0≤3/Y)).trans ?_
  rw [sqrt_mul (exp_pos _).le,log_mul (exp_ne_zero _) hy.ne',log_exp]
  have H : 2*sqrt (exp 1)*sqrt Y*(1+log Y) ≤ 8*sqrt Y*log Y := by
    have h1 := mul_le_mul_of_nonneg_right es (show 0 ≤ sqrt Y*(1+log Y) by positivity)
    have h2 := mul_nonneg (sqrt_nonneg Y) (show 0 ≤ log Y-1 by linarith)
    nlinarith
  calc 3/Y*(2*(sqrt (exp 1)*sqrt Y)*(1+log Y)) = 3/Y*(2*sqrt (exp 1)*sqrt Y*(1+log Y)) := by ring
       _ ≤ 3/Y*(8*sqrt Y*log Y) := mul_le_mul_of_nonneg_left H (by positivity)
       _ = _ := by field_simp [hy.ne',hs0.ne']; rw [sq_sqrt hy.le]; ring
end
end V7
