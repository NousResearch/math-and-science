import Lemmas.BinomialBound
import Lemmas.WitnessNodes
theorem sb_final_constants {m p d k : ℕ} {X : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hp : (p:ℝ)+1 ≤ X) (hk₁ : X ≤ (k:ℝ)) (hk₂ : (k:ℝ) ≤ 2*X) (hg : (3:ℝ)^(sbDegree m) ≤ (2:ℝ)^p*((d+1+2*k).choose (2*k):ℝ)*((36:ℝ)^k)^2) : (1/160:ℝ)*Real.sqrt (m:ℝ) ≤ X*Real.log (2+(d:ℝ)/X) := by
  let L := Real.log (2+(d:ℝ)/X)
  have hx : 0<X := by linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hk : (0:ℝ)<k := hx.trans_le hk₁
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hkn : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith [Nat.cast_nonneg (α:=ℝ) p])
  let t : ℝ := 1+((d:ℝ)+1)/(2*(k:ℝ))
  have ht : 0<t := by dsimp [t]; positivity
  have htL : Real.log t ≤ L := by
    apply Real.log_le_log ht
    have hr : ((d:ℝ)+1)/(2*(k:ℝ)) ≤ d/X := by
      apply (div_le_div_iff₀ (by positivity) hx).2
      nlinarith [mul_le_mul_of_nonneg_left hk₁ (by positivity : 0 ≤ (d:ℝ)), mul_le_mul_of_nonneg_right hd' hx.le]
    dsimp [t]; linarith
  have h2L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [show 0 ≤ (d:ℝ)/X by positivity])
  have hL : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans h2L
  have hchoose := sb_choose_exp (n:=d+1+2*k) (h:=2*k) (by omega) (by omega)
  have hbase : Real.exp 1 * ((d+1+2*k:ℕ):ℝ)/((2*k:ℕ):ℝ) = Real.exp 1*t := by dsimp [t]; push_cast; field_simp; ring
  rw [hbase] at hchoose
  have hG := hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose (by positivity : 0 ≤ (2:ℝ)^p)) (by positivity : 0 ≤ ((36:ℝ)^k)^2))
  have hlog := Real.log_le_log (by positivity : 0<(3:ℝ)^(sbDegree m)) hG
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : 1 ≤ Real.log 3 := ((Real.lt_log_iff_exp_lt (by norm_num)).2 he3).le
  have h36 : 1+Real.log 36 ≤ 7 * Real.log 2 := by
    have h := Real.log_le_log (by positivity : 0<Real.exp 1 * 36) (show Real.exp 1 * 36 ≤ (2:ℝ)^7 by norm_num; linarith)
    rwa [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
  have hD := (sb_witness_nodes hm).2.2
  have hdlog := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (sbDegree m:ℝ))
  have hconst : 1+Real.log t +Real.log 36 ≤ 8*L := by linarith
  have he₁ := mul_le_mul_of_nonneg_left h2L (by positivity : 0 ≤ (p:ℝ))
  have he₂ := mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ X by linarith) hL
  have he₃ := mul_le_mul_of_nonneg_left hconst (by positivity : 0 ≤ (k:ℝ))
  have he₄ := mul_le_mul_of_nonneg_right hk₂ hL
  change (1/160:ℝ)*Real.sqrt (m:ℝ) ≤ X*L
  nlinarith [mul_nonneg hx.le hL]
