import Mathlib
open Complex MeasureTheory Set Filter Topology Asymptotics
namespace V7
noncomputable def abelInt (A : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ in Ioi 1, A x * (x : ℂ)^(-(s+1))
theorem abelDiff {A : ℝ → ℂ} {B : ℝ} (hA : Measurable A) (hb : ∀ x, ‖A x‖ ≤ B) (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ (abelInt A) s := by
  let f := (Ioi (1:ℝ)).indicator A
  have hf (x : ℝ) : ‖f x‖ ≤ B := by
    by_cases h : x ∈ Ioi (1:ℝ)
    · simpa [f,h] using hb x
    · simpa [f,h] using (norm_nonneg (A x)).trans (hb x)
  have he : abelInt A = fun z => mellin f (-z) := by
    funext z; unfold mellin abelInt
    have e (x : ℝ) : (x:ℂ)^(-z-1) • f x = (Ioi (1:ℝ)).indicator (fun t : ℝ => A t*(t:ℂ)^(-(z+1))) x := by
      rw [show -(z+1) = -z-1 by ring]; by_cases h : x ∈ Ioi (1:ℝ) <;> simp [f,h,smul_eq_mul,mul_comm]
    simp_rw [e]; rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]
  rw [he]
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-s.re-1))
    · apply LocallyIntegrable.locallyIntegrableOn; apply locallyIntegrable_iff.mpr; intro K hK
      apply (integrableOn_const (C:=B) hK.measure_lt_top.ne).mono' (hA.indicator measurableSet_Ioi).aestronglyMeasurable
      exact Eventually.of_forall hf
    · apply IsBigO.of_bound B; filter_upwards with x; simpa using hf x
    · simpa using hs
    · apply IsBigO.of_bound 0
      filter_upwards [mem_nhdsWithin_of_mem_nhds (t := Ioi (0:ℝ)) (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
      have H : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
      simp [f,H]
    · simp
  exact hm.comp s differentiableAt_id.neg

theorem abelBound {A : ℝ → ℂ} {B : ℝ} (hb : ∀ x, ‖A x‖ ≤ B) (s : ℂ) (hs : 0 < s.re) : ‖abelInt A s‖ ≤ B / s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re+1) < -1) (by norm_num : (0:ℝ) < 1)).const_mul B
  have H := norm_integral_le_of_norm_le hi (f:=fun t : ℝ => A t * (t : ℂ)^(-(s+1))) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht']; simp only [neg_re,add_re,one_re]; gcongr; exact hb t)
  apply H.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(s.re+1) < -1) (by norm_num : (0:ℝ)<1)]; simp; ring
end V7
