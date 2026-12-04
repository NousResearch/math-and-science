import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology
open PowerSeries
namespace V7.Lambert
private theorem scalar_uniq (c : ℕ → ℂ) {r : ℝ≥0} (hr : 0 < r) (hs : ∀ z : ℂ, ‖z‖ ≤ (r : ℝ) → HasSum (fun n => c n*z^n) 0) : c = 0 := by
  let P := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (r : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_summable
    have H := (hs ((r : ℝ) : ℂ) (by simp)).summable.norm
    simpa [P, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using H
  have hz : HasFPowerSeriesOnBall (0 : ℂ → ℂ) P 0 (r : ℝ≥0∞) := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hr, ?_⟩
    intro z h
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at h
    simpa [P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs z (NNReal.coe_le_coe.mpr h.le)
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hz.hasFPowerSeriesAt.eq_zero
 theorem nested_zero (F : PowerSeries (PowerSeries ℂ)) {r s : ℝ≥0} (hr : 0<r) (hs : 0<s) (g : ℕ → ℂ → ℂ) (hg : ∀ m q, ‖q‖ ≤ (r:ℝ) → HasSum (fun n => coeff n (coeff m F)*q^n) (g m q)) (hf : ∀ q z : ℂ, ‖q‖ ≤ (r:ℝ) → ‖z‖ ≤ (s:ℝ) → HasSum (fun m => g m q*z^m) 0) : F=0 := by
  have hg0 (q : ℂ) (hq : ‖q‖ ≤ (r:ℝ)) := scalar_uniq (fun m => g m q) hs (fun z hz => hf q z hq hz)
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  have he := scalar_uniq (fun k => coeff k (coeff m F)) hr (fun q hq => by
    have e : g m q = 0 := congrFun (hg0 q hq) m
    rw [← e]; exact hg m q hq)
  simpa using congrFun he n
end V7.Lambert
