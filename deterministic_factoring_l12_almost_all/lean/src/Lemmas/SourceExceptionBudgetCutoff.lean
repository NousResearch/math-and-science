import Lemmas.SearchSource
open Real
namespace V7
noncomputable section
lemma exceptionScale_eq (X : ℕ) (B : ℝ) : scale X B = exp (B*(√(log X)*√(log (log X)))) := by rw [scale,show 1-(1/2:ℝ)=1/2 by norm_num,←sqrt_eq_rpow,←sqrt_eq_rpow];ring_nf
lemma exceptionDyadicLogs {X N : ℕ} (hX : 16 ≤ X) (hN : X/2 ≤ N) : 1 ≤ log (X:ℝ) ∧ log (X:ℝ) ≤ 2*(N.size:ℝ) ∧ log (log (X:ℝ)) ≤ 2*(N.size.size:ℝ) := by
  have hn : 0 < N := by omega
  have hn' : 0 < N.size := Nat.size_pos.mpr hn
  have hm : 0 < N.size.size := Nat.size_pos.mpr hn'
  have he : X < 2 ^ (N.size+1) := by have ht := Nat.lt_size_self N; rw [pow_succ];omega
  have hl := log_le_log (by positivity : 0<(X:ℝ)) (by exact_mod_cast he.le : (X:ℝ)≤(2:ℝ)^(N.size+1))
  rw [log_pow,Nat.cast_add_one] at hl
  have hns : (1:ℝ)≤N.size := by exact_mod_cast hn'
  have hms : (1:ℝ)≤N.size.size := by exact_mod_cast hm
  have hx : 1≤log (X:ℝ) := by have h := log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num;exact_mod_cast hX : (2:ℝ)^4≤X);rw [log_pow] at h;norm_num at h;linarith [log_two_gt_d9]
  have h₂ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hL : log (X:ℝ) ≤ 2*(N.size:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0≤(N.size:ℝ)+1 by positivity)]
  have hnlog := log_le_log (by positivity : 0<(N.size:ℝ)) (by exact_mod_cast (Nat.lt_size_self N.size).le : (N.size:ℝ)≤(2:ℝ)^N.size.size)
  rw [log_pow] at hnlog
  have h := log_le_log (by linarith : 0<log (X:ℝ)) hL
  rw [log_mul (by norm_num) (by positivity)] at h
  exact ⟨hx,hL,by nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) N.size.size)]⟩
/-- Uniform in the entire input interval, using the actual nested bit sizes and integer square root. -/
theorem sourceExceptionBudgetCutoff {X N D : ℕ} (hX : 16 ≤ X) (hN : X/2 ≤ N) {B : ℝ} (hB : 0 ≤ B) (hD : 8*B ≤ (D:ℝ)) : scale X B ≤ (cutoff D N:ℝ) := by
  obtain ⟨hx,hn,hm⟩ := exceptionDyadicLogs hX hN
  let t := (N.size*N.size.size).sqrt
  have hpos : 0 < N := by omega
  have hnp := Nat.size_pos.mpr hpos
  have hmp := Nat.size_pos.mpr hnp
  have ht : 1 ≤ t := Nat.sqrt_pos.mpr (Nat.mul_pos hnp hmp)
  have he : N.size*N.size.size < (t+1)^2 := Nat.lt_succ_sqrt' _
  have hsq : (N.size:ℝ)*N.size.size ≤ (2*(t:ℝ))^2 := by
    have he' : (N.size:ℝ)*N.size.size < ((t:ℝ)+1)^2 := by exact_mod_cast he
    have ht' : (1:ℝ)≤t := by exact_mod_cast ht
    exact he'.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hll := log_nonneg hx
  have hs : √(log X)*√(log (log X)) ≤ 4*(t:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by linarith),sq_sqrt hll]
    nlinarith only [mul_le_mul hn hm hll (by positivity),hsq]
  rw [exceptionScale_eq,cutoff,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^(D*t)=exp ((D*t:ℕ)*log 2) by rw [exp_nat_mul,exp_log (by norm_num)]]
  apply exp_le_exp.mpr
  push_cast
  have hh : B*4 ≤ (D:ℝ)*log 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (show 0≤log 2-1/2 by linarith [log_two_gt_d9])]
  exact (mul_le_mul_of_nonneg_left hs hB).trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) t))
end
end V7
