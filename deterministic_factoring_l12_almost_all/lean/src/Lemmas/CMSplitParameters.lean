import Lemmas.SpectralPrimeSampler
open Real Filter
namespace V7
theorem cmSplitParameters (K : ℝ) (hK : 0<K) : ∀ᶠ p : ℕ in atTop, let Y := sqrt (p:ℝ)/6; exp 4 ≤ Y ∧ 1728 ≤ Y ∧ ∀ M : ℕ, 0<M → M ≤ 16*p → samplerErr K Y M ≤ 1/4 := by
  have raw := (isLittleO_log_rpow_rpow_atTop (3:ℕ) (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero
  have hl : Tendsto (fun x : ℝ => (log x)^3 / sqrt x) atTop (nhds 0) := by simpa only [rpow_natCast,sqrt_eq_rpow] using raw
  have hs : Tendsto (fun p : ℕ => sqrt (p:ℝ)/6) atTop atTop := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hbig := hs.eventually (eventually_ge_atTop (max (exp 4) 1728))
  have hsm := hs.eventually (hl.eventually_le_const (by positivity : 0 < 1 / (12*K)))
  filter_upwards [hbig,hsm] with p hb he
  let Y := sqrt (p:ℝ)/6
  change max (exp 4) 1728 ≤ Y at hb
  change (log Y)^3 / sqrt Y ≤ 1/(12*K) at he
  obtain ⟨hb1,hb2⟩ := max_le_iff.mp hb
  refine ⟨hb1,hb2,?_⟩;intro M hm hM
  have eqp : (p:ℝ)=36*Y^2 := by dsimp [Y];rw [div_pow,sq_sqrt (by positivity)];ring
  have hmR : (M:ℝ) ≤ 16*(p:ℝ) := by exact_mod_cast hM
  have hm0 : 0<(M:ℝ) := by exact_mod_cast hm
  have hm3 : (M:ℝ)*3 ≤ Y^3 := by nlinarith only [eqp,hmR,mul_nonneg (sub_nonneg.mpr hb2) (sq_nonneg Y)]
  have hmLog := log_le_log (by positivity : 0<(M:ℝ)*3) hm3
  rw [log_pow] at hmLog;norm_num at hmLog
  have hc : 0≤K*(sqrt Y)⁻¹*(log Y)^2 := by positivity
  calc
    samplerErr K Y M ≤ K*(sqrt Y)⁻¹*(log Y)^2*(3*log Y) := mul_le_mul_of_nonneg_left hmLog hc
    _ = (3*K)*((log Y)^3/sqrt Y) := by ring
    _ ≤ (3*K)*(1/(12*K)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 1/4 := by field_simp;ring
end V7
