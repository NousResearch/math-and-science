import Lemmas.SourceExceptionBudgetSampler
open Real
namespace V7
lemma exceptionCutoff_mono (D : ℕ) {N N' : ℕ} (h : N ≤ N') : cutoff D N ≤ cutoff D N' := by
  have h₁ := Nat.size_le_size h
  have h₂ := Nat.size_le_size h₁
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt (Nat.mul_le_mul h₁ h₂)))
lemma exceptionCutoff_base {X D : ℕ} (hX : 16 ≤ X) : 2^D ≤ cutoff D (X/2) := by
  have hn := Nat.size_pos.mpr (by omega : 0 < X/2)
  have hm := Nat.size_pos.mpr hn
  have ht := Nat.sqrt_pos.mpr (Nat.mul_pos hn hm)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right D ht)
lemma exceptionFailForcesSize {D X N : ℕ} (hX : 16 ≤ X) (hN : X/2 ≤ N) (hnx : N ≤ X) (hn : ¬ N.Prime) (hf : search D N = 0) : cutoff D (X/2) ≤ X ∧ (D:ℝ)/2 ≤ log (X:ℝ) := by
  have hn4 : 4≤N := by omega
  have hu := (exceptionCutoff_mono D hN).trans (((searchFailsIff hn4 hn).mp hf).1.le.trans ((Nat.minFac_le (by omega)).trans hnx))
  have hx : (2:ℝ)^D ≤ X := by exact_mod_cast (exceptionCutoff_base hX).trans hu
  have H := log_le_log (by positivity) hx
  rw [log_pow] at H
  exact ⟨hu, by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (show 0≤log 2-1/2 by linarith [log_two_gt_d9])]⟩
lemma exceptionSignError {X M : ℕ} {K : ℝ} (hX : 16≤X) (hK : 0≤K) (hM : 0<M) (hm : M≤X^2) (hsize : (2400*K)^2 ≤ log (X:ℝ)) : samplerErr K ((log (X:ℝ))^5) M ≤ 1/8 := by
  let L := log (X:ℝ)
  have hL : 1≤L := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hL' : 0<L := by linarith
  have hM' : (0:ℝ)<M := by positivity
  have hm' : (M:ℝ)≤(X:ℝ)^2 := by exact_mod_cast hm
  have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hlM : log ((M:ℝ)*3) ≤ 3*L := by
    have H := log_le_log hM' hm'
    rw [log_pow] at H
    norm_num at H
    have hh := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast (by omega : 3≤X) : (3:ℝ)≤X)
    rw [log_mul hM'.ne' (by norm_num)];dsimp [L];linarith
  have H := log_le_rpow_div hL'.le (by norm_num : 0<(1/2:ℝ))
  rw [←sqrt_eq_rpow] at H
  have hl : log L ≤ 2*√L := by linarith
  have ht : (log (L^5))^2 ≤ 100*L := by
    rw [log_pow];norm_num
    have m := pow_le_pow_left₀ (log_nonneg hL) hl 2
    rw [mul_pow,sq_sqrt hL'.le] at m;nlinarith
  have he : √(L^5)=L^2*√L := by rw [show L^5 = (L^2)^2*L by ring,sqrt_mul (by positivity),sqrt_sq (by positivity)]
  have hk : 2400*K ≤ √L := le_sqrt_of_sq_le hsize
  unfold samplerErr
  change K*(√(L^5))⁻¹*(log (L^5))^2*log ((M:ℝ)*3) ≤ _
  rw [he]
  have hd : 0<L^2*√L := by positivity
  calc
    _ = (K*(log (L^5))^2*log ((M:ℝ)*3))/(L^2*√L) := by ring
    _ ≤ (K*(100*L)*(3*L))/(L^2*√L) := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ht hK) hlM (log_nonneg (by linarith)) (by positivity)) hd.le
    _ ≤ _ := by apply (div_le_iff₀ hd).mpr;nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg L)]
lemma exceptionLoopHeight {X N : ℕ} (hX : 16≤X) (hN : X/2≤N) (hl : 256 ≤ log (X:ℝ)) : ⌈exp 1*(log (X:ℝ))^5⌉₊ ≤ N.size^6 := by
  have hn := (exceptionDyadicLogs hX hN).2.1
  have h := pow_le_pow_left₀ (log_natCast_nonneg X) hn 6
  have h' := mul_le_mul_of_nonneg_right hl (pow_nonneg (log_natCast_nonneg X) 5)
  apply Nat.ceil_le.mpr
  push_cast
  have he := mul_le_mul_of_nonneg_right (show exp 1≤4 by linarith [exp_one_lt_d9]) (pow_nonneg (log_natCast_nonneg X) 5)
  nlinarith only [he,h,h']
set_option maxHeartbeats 1000000 in
/-- Large D forces both sampler parameter packets on every failure, without an eventual-range split. -/
theorem sourceExceptionBudgetParameters {D X N : ℕ} {K L : ℝ} (hX : 16 ≤ X) (hN : X/2 ≤ N) (hnx : N ≤ X) (hn : ¬ N.Prime) (hf : search D N = 0) (hK : 0 ≤ K) (hD : 800 ≤ D) (hDK : 2*(2400*K)^2 ≤ (D:ℝ)) (hDL : 800*L^2 ≤ (D:ℝ)) :
  let U := cutoff D (X/2); let Y := (U:ℝ)/4; let Z := (log (X:ℝ))^5; let H := ⌈exp 1*Z⌉₊;
  U ≤ X ∧ 4 ≤ U ∧ exp 4 ≤ Z ∧ samplerErr K Z 1 ≤ 1/2 ∧ samplerErr K Z X ≤ 1/8 ∧ exp 4 ≤ Y ∧ samplerErr L Y 1 ≤ 1/2 ∧ H ≤ N.size^6 ∧ H ≤ U ∧ exp 1*Y ≤ (cutoff D N:ℝ) := by
  dsimp only
  let U := cutoff D (X/2)
  let l := log (X:ℝ)
  obtain ⟨hu,hl⟩ := exceptionFailForcesSize hX hN hnx hn hf
  have hDr : (800:ℝ) ≤ D := by exact_mod_cast hD
  have hbig : 400 ≤ l := by dsimp [l];linarith only [hDr,hl]
  have h1 : 1 ≤ l := by linarith only [hbig]
  have hl0 : 0≤l := by linarith only [hbig]
  have h6 : l^6 ≤ (U:ℝ) := (exceptionLogPow hX 6).trans (sourceExceptionBudgetCutoff hX le_rfl (by norm_num) (by norm_num;omega))
  have h7 : l^7 ≤ (U:ℝ) := (exceptionLogPow hX 7).trans (sourceExceptionBudgetCutoff hX le_rfl (by norm_num) (by norm_num;omega))
  have hx1 : X≤X^2 := Nat.le_pow (by decide)
  have h : (2400*K)^2 ≤ log (X:ℝ) := by linarith only [hl,hDK]
  have hs := exceptionSignError hX hK (M:=X) (by omega) hx1 h
  have hs1 := exceptionSignError hX hK (M:=1) (by decide) (by omega) h
  have hL1 : l ≤ l^5 := by simpa using pow_le_pow_right₀ h1 (by decide : 1≤5)
  have hh : exp 4 ≤ l := by
    have z := pow_le_pow_left₀ (exp_pos 1).le (show exp 1≤3 by linarith [exp_one_lt_d9]) 4
    rw [←exp_nat_mul] at z;norm_num at z;linarith only [z,hbig]
  have hu₄ : (4:ℝ) ≤ U := by nlinarith only [hbig,hL1,h6,pow_le_pow_right₀ h1 (by decide : 5≤6)]
  have hUn : 4 ≤ U := by exact_mod_cast hu₄
  have hY : exp 4 ≤ (U:ℝ)/4 := by
    have hh' : 4*l^5 ≤ l^6 := by nlinarith only [mul_le_mul_of_nonneg_right (show 4≤l by linarith only [hbig]) (pow_nonneg hl0 5)]
    nlinarith only [hh,hL1,hh',h6]
  have hE := exceptionSamplerSquared hX hUn hu (M:=1) (by decide) (by omega) L
  have hsmall : samplerErr L ((U:ℝ)/4) 1 ≤ 1/2 := by
    have HH : 400*L^2 ≤ l := by dsimp [l];linarith only [hl,hDL]
    have hpow := mul_le_mul_of_nonneg_right HH (pow_nonneg hl0 6)
    change (samplerErr L ((U:ℝ)/4) 1)^2*(U:ℝ) ≤ 100*L^2*l^6 at hE
    by_contra! hbad
    have hh' := mul_lt_mul_of_pos_right ((sq_lt_sq₀ (by norm_num : (0:ℝ)≤1/2) (by linarith only [hbad])).mpr hbad) (show 0<(U:ℝ) by linarith only [hu₄])
    nlinarith only [hE,h7,hpow,hh']
  have hH : ⌈exp 1*l^5⌉₊ ≤ U := by
    apply Nat.ceil_le.mpr
    have z := mul_le_mul_of_nonneg_right (show exp 1≤l by linarith only [hbig,exp_one_lt_d9]) (pow_nonneg hl0 5)
    nlinarith only [z,h6]
  have hYloop : exp 1*((U:ℝ)/4) ≤ (cutoff D N:ℝ) := by
    have z := mul_le_mul_of_nonneg_right (show exp 1≤4 by linarith [exp_one_lt_d9]) (show 0≤(U:ℝ)/4 by positivity)
    have u' : (U:ℝ) ≤ cutoff D N := by exact_mod_cast exceptionCutoff_mono D hN
    linarith only [u',z]
  exact ⟨hu,hUn,hh.trans hL1,by linarith only [hs1],hs,hY,hsmall,exceptionLoopHeight hX hN (by change 256≤l;linarith only [hbig]),hH,hYloop⟩
end V7
