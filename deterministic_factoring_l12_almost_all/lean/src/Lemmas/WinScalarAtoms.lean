import Lemmas.WindowFactorialBudget
open Real
namespace V7
private lemma winScLower {p : ℕ} {l : ℝ} (hl : 1 ≤ l) (h : l ≤ log p) : exp (2*winS l) ≤ scale p 2 := by
  unfold scale winS
  rw [show (1-(1/2:ℝ))=1/2 by norm_num, ←sqrt_eq_rpow, ←sqrt_eq_rpow, sqrt_mul (by linarith : 0 ≤ l)]
  apply exp_le_exp.mpr
  have hh := log_le_log (by linarith : 0<l) h
  have h₁ := sqrt_le_sqrt h
  have h₂ := sqrt_le_sqrt hh
  nlinarith only [mul_le_mul h₁ h₂ (sqrt_nonneg _) (sqrt_nonneg _)]
theorem winScalarAtoms {P p k : ℕ} {l s y : ℝ} (hP : 0 < P) (hp : P ≤ p) (hl : l = winL P) (hs : s = winS l) (hy : 1000000 ≤ y) (hys : y ≤ s) (hsl : s ≤ l/100) (hks : (k:ℝ) ≤ y/1000) (hf : (k.factorial:ℝ)*(log (exp 1*exp y+1))^k ≤ exp ((6/5)*s)) : 2 ≤ scale p 2 ∧ exp 1*exp y+1 ≤ scale p 2 ∧ (sqrt p/scale p 2+1)*k.factorial*((log (exp 1*exp y+1))^k/((p:ℝ)/4)*(1/winDelta P)) ≤ exp (-10*(k:ℝ)-10) := by
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hp' : (0:ℝ)<p := by exact_mod_cast hP.trans_le hp
  have hPp : (P:ℝ)≤p := by exact_mod_cast hp
  have hlP : l ≤ log P := by unfold winL at hl; rw [log_div hP'.ne' (by norm_num)] at hl; linarith [log_two_gt_d9]
  have hlp := hlP.trans (log_le_log hP' hPp)
  have hsc : exp (2*s) ≤ scale p 2 := hs ▸ winScLower (by linarith) hlp
  have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have heY : 1 ≤ exp 1*exp y := by rw [←exp_add]; exact one_le_exp (by linarith)
  have hbig : exp 1*exp y+1 ≤ exp (2*s) := calc
    _ ≤ exp 1*(exp 1*exp y) := by nlinarith [mul_le_mul_of_nonneg_right he2 (by positivity : 0≤exp 1*exp y)]
    _ ≤ _ := by rw [←exp_add,←exp_add]; exact exp_le_exp.mpr (by linarith)
  refine ⟨(by linarith : 2 ≤ exp 1*exp y+1).trans (hbig.trans hsc),hbig.trans hsc,?_⟩
  have hsp := sqrt_pos.mpr hp'
  have hSP := sqrt_pos.mpr hP'
  have hS0 : 0 < scale p 2 := (exp_pos _).trans_le hsc
  let A := exp (-10*(k:ℝ)-10)
  have ha : 400*exp ((6/5)*s)/exp (2*s) ≤ A/2 := by
    apply (log_le_log_iff (by positivity) (div_pos (exp_pos _) (by norm_num))).mp
    simp (disch := positivity) only [log_div,log_mul,log_exp]
    linarith [log_le_self (by norm_num : 0≤(400:ℝ)),log_two_lt_d9]
  have hb : 400*exp ((6/5)*s)/sqrt p ≤ A/2 := by
    apply (log_le_log_iff (by positivity) (div_pos (exp_pos _) (by norm_num))).mp
    simp (disch := positivity) only [log_div,log_mul,log_exp,log_sqrt]
    linarith [log_le_self (by norm_num : 0≤(400:ℝ)),log_two_lt_d9]
  have hroot : sqrt P ≤ sqrt p := sqrt_le_sqrt hPp
  have hB0 : 0 ≤ log (exp 1*exp y+1) := log_nonneg (by linarith)
  have hrew : (sqrt p/scale p 2+1)*k.factorial*((log (exp 1*exp y+1))^k/((p:ℝ)/4)*(1/winDelta P)) = ((sqrt p/scale p 2+1)*(400*sqrt P)/(p:ℝ))*((k.factorial:ℝ)*(log (exp 1*exp y+1))^k) := by unfold winDelta; field_simp; ring
  rw [hrew]
  calc
    _ ≤ ((sqrt p/scale p 2+1)*(400*sqrt p)/(p:ℝ))*exp ((6/5)*s) := by gcongr <;> positivity
    _ = 400*exp ((6/5)*s)/scale p 2+400*exp ((6/5)*s)/sqrt p := by field_simp; nlinarith only [sq_sqrt hp'.le, show (sqrt (p:ℝ))^3 = p*sqrt p by rw [pow_succ,sq_sqrt hp'.le]] <;> ring_nf at *
    _ ≤ A := by have H := div_le_div_of_nonneg_left (by positivity : 0 ≤ 400*exp ((6/5)*s)) (exp_pos _) hsc; linarith only [H,ha,hb]
end V7
