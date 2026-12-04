import Lemmas.SourceExceptionBudgetCounts
import Lemmas.SourceExceptionBudgetAbsorb
import Lemmas.SamplerChartSlice
open Real
namespace V7
lemma exceptionScale_mono {p X : ℕ} (h : 2 ≤ p) (hp : p ≤ X) {c : ℝ} (hc : 0 ≤ c) : scale p c ≤ scale X c := by
  have hp0 : 0 < (p:ℝ) := by positivity
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast h
  have hl := log_le_log hp0 (by exact_mod_cast hp : (p:ℝ)≤X)
  have hll := log_le_log (log_pos hp1) hl
  simp only [exceptionScale_eq,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_le_sqrt hl) (sqrt_le_sqrt hll) (by positivity) (by positivity)) hc
lemma exceptionModulusBound {p : ℕ} (hp : 0 < p) : floorModulus p ≤ 8*p := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr hp).ne'
  have he := Nat.lt_size.mp (by omega : l<p.size)
  dsimp [floorModulus];rw [hl,pow_add,pow_succ];norm_num;nlinarith
lemma exceptionSamplerSquared {X U M : ℕ} (hX : 16 ≤ X) (hU : 4 ≤ U) (hu : U ≤ X) (hM : 0<M) (hm : M ≤ 8*X) (K : ℝ) :
  (samplerErr K ((U:ℝ)/4) M)^2*(U:ℝ) ≤ 100*K^2*(log X)^6 := by
  let Y : ℝ := (U:ℝ)/4
  let L := log (X:ℝ)
  have hL : 1≤L := (exceptionDyadicLogs (N:=X/2) hX le_rfl).1
  have hU' : (4:ℝ) ≤ U := by exact_mod_cast hU
  have hY : 1 ≤ Y := by dsimp [Y];linarith
  have hy : 0 < Y := by linarith
  have hX' : (0:ℝ)<X := by positivity
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0:ℝ)<M := by positivity
  have hu' : (U:ℝ)≤X := by exact_mod_cast hu
  have hm'' : (M:ℝ)≤8*X := by exact_mod_cast hm
  have hlogY := log_le_log hy (by dsimp [Y];linarith : Y≤(X:ℝ))
  have hY4 : (log Y)^4 ≤ L^4 := pow_le_pow_left₀ (log_nonneg hY) hlogY 4
  have hlogM : log ((M:ℝ)*3) ≤ 5*L := by
    have h₁ : (24:ℝ) ≤ 2^5 := by norm_num
    have h₂ := log_le_log (by norm_num : (0:ℝ)<24) h₁
    rw [log_pow] at h₂
    have H := log_le_log (by positivity : 0<(M:ℝ)*3) (by linarith : (M:ℝ)*3 ≤ 24*X)
    rw [log_mul (by norm_num) hX'.ne'] at H
    dsimp [L] at *;norm_num at h₂;linarith [log_two_lt_d9]
  have hM2 := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ (M:ℝ)*3)) hlogM 2
  have hUeq : (U:ℝ) = 4*(√Y)^2 := by rw [sq_sqrt hy.le];dsimp [Y];ring
  change (K*(√Y)⁻¹*(log Y)^2*log ((M:ℝ)*3))^2*(U:ℝ) ≤ 100*K^2*L^6
  rw [hUeq]
  calc
    _ = 4*K^2*((log Y)^4*(log ((M:ℝ)*3))^2) := by field_simp [ne_of_gt (sqrt_pos.2 hy)] <;> ring
    _ ≤ 4*K^2*(L^4*(5*L)^2) := mul_le_mul_of_nonneg_left (mul_le_mul hY4 hM2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
/-- Sum the actual chart-slice bound over positive p and at most H possible signs, without a disjointness hypothesis. -/
theorem sourceExceptionBudgetSampler {X U H : ℕ} (hX : 16 ≤ X) (hU : 4 ≤ U) (hu : U ≤ X) (K : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2≤p ∧ p≤X) (S : ℕ → ℕ → Finset ℕ) (hs : ∀ p ∈ P, ∀ s ∈ Finset.Ioc 0 H, ((S p s).card:ℝ) ≤ 288*(X:ℝ)*(samplerErr K ((U:ℝ)/4) (floorModulus p))^2*scale p 3/(p:ℝ)) :
  (((P.biUnion (fun p => (Finset.Ioc 0 H).biUnion (S p))).card):ℝ) ≤ 28800*K^2*X*(log X)^6*scale X 3/U * H * (1+log X) := by
  let C := 28800*K^2*X*(log X)^6*scale X 3/U
  have hU' : (0:ℝ)<U := by positivity
  have hS (x : ℕ) : 0<scale x 3 := exp_pos _
  have hC : 0≤C := by dsimp [C];positivity [hS X]
  have bound (p : ℕ) (hp : p∈P) (s : ℕ) (h : s∈Finset.Ioc 0 H) : ((S p s).card:ℝ) ≤ C*(p:ℝ)⁻¹ := by
    obtain ⟨hp2,hpx⟩ := hP p hp
    have hm := (exceptionModulusBound (p:=p) (by omega)).trans (Nat.mul_le_mul_left 8 hpx)
    have he := (le_div_iff₀ hU').mpr (exceptionSamplerSquared hX hU hu (show 0<floorModulus p by unfold floorModulus;positivity) hm K)
    apply (hs p hp s h).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 288*(X:ℝ)*(100*K^2*(log X)^6/U)*scale X 3 := mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) (exceptionScale_mono hp2 hpx (by norm_num)) (hS _).le (by positivity)
      _ = C := by dsimp [C];ring
  have harm := exceptionHarmonic X P (fun p hp => Finset.mem_Ioc.mpr ⟨by have := (hP p hp).1;omega,(hP p hp).2⟩)
  calc
    _ ≤ ∑ p ∈ P, (((Finset.Ioc 0 H).biUnion (S p)).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, ∑ s ∈ Finset.Ioc 0 H, ((S p s).card:ℝ) := Finset.sum_le_sum (fun p _ => by exact_mod_cast Finset.card_biUnion_le)
    _ ≤ ∑ p ∈ P, ∑ _s ∈ Finset.Ioc 0 H, C*(p:ℝ)⁻¹ := Finset.sum_le_sum fun p hp => Finset.sum_le_sum (bound p hp)
    _ = (C*(H:ℝ))*∑ p ∈ P, (p:ℝ)⁻¹ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left harm (by positivity)
end V7
