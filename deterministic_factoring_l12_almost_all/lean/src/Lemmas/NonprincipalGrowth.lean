import Lemmas.LPartialSum
import Lemmas.AbelHalfPlane
open Complex MeasureTheory Set Filter Topology Asymptotics
namespace V7
theorem nonprincipalGrowth (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) : ‖χ.LFunction s‖ ≤ ‖s‖ * (q/s.re) := by
  let S (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  let A (x : ℝ) := S ⌊x⌋₊
  have hb (x : ℝ) : ‖A x‖ ≤ q := lPartialSum q χ hχ _
  have hm : Measurable A := (measurable_of_countable S).comp Nat.measurable_floor
  let U := {z : ℂ | 0 < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z => z * abelInt A z) U := fun z hz => (differentiableAt_id.mul (abelDiff hm hb z hz)).differentiableWithinAt
  have hL : DifferentiableOn ℂ χ.LFunction U := fun z _ => (χ.differentiableAt_LFunction z (Or.inr hχ)).differentiableWithinAt
  have ha : χ.LFunction =ᶠ[𝓝 (2:ℂ)] (fun z => z * abelInt A z) := by
    have H : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [H] with z hz
    have hz' : 1 < z.re := hz
    rw [χ.LFunction_eq_LSeries hz', abelInt]
    apply LSeries_eq_mul_integral _ (r:=0) le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hz')
    apply IsBigO.of_bound (q:ℝ); filter_upwards with n; simpa using lPartialSum q χ hχ n
  have h := (hL.analyticOnNhd hu).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hu) (convex_halfSpace_re_gt 0).isPreconnected (z₀:=(2:ℂ)) (by simp [U]) ha
  rw [h hs, norm_mul]; gcongr; exact abelBound hb s hs
end V7
