import Lemmas.CubicAbsBase
namespace Spin10InstantonComplex
theorem cAbs_zero (x y z : CSlot) : cAbs x y z = 0 := by
  by_cases H : z = x ^^^ y
  · rw [H]; exact cAbs_on _ _
  · simp [cAbs,fun g => cVal_off g x y z H]
theorem cNorm_abs (h : CSlot) : (∑ p : RealGen, cNorm h (some p)) + (3:ℝ) • cNorm h none = 0 := by
  ext t
  change (EuclideanSpace.proj t) ((∑ p : RealGen, cNorm h (some p)) + (3:ℝ) • cNorm h none) = (0:ℝ)
  rw [map_add,map_sum,map_smul]
  change (∑ p : RealGen, cNorm h (some p) t) + 3 * cNorm h none t = 0
  have E := congrArg (fun z : ℤ => (z:ℝ)) (cAbs_zero (t.val 0 ^^^ h) (t.val 1 ^^^ h) (t.val 2 ^^^ h))
  unfold cAbs at E; push_cast at E
  simp_rw [cNorm_eval,fun g => cVal_translate h g (t.val 0) (t.val 1) (t.val 2)]; exact E
theorem cubic_absorption : W3_spin10 = W3 := by
  have hm (i : CSlot) (g : RealGen) : realThreeCol (i,some g) ∈ W3_spin10 := by rw [realThree_spans.1]; exact Submodule.subset_span ⟨(i,g),rfl⟩
  apply le_antisymm
  · rw [realThree_spans.1,realThree_spans.2]; apply Submodule.span_le.mpr; rintro _ ⟨⟨i,g⟩,rfl⟩; exact Submodule.subset_span ⟨(i,some g),rfl⟩
  · rw [realThree_spans.2]; apply Submodule.span_le.mpr; rintro _ ⟨⟨i,(_|p)⟩,rfl⟩
    · let h := i ^^^ cD none
      have nh : (cS none h : ℝ) ≠ 0 := by have Hs := cS_sq none h; exact_mod_cast (show cS none h ≠ 0 by intro h0; simp [h0] at Hs)
      have e : h ^^^ cD none = i := (by decide +kernel : ∀ i : CSlot, (i ^^^ cD none) ^^^ cD none = i) i
      have m : (∑ p : RealGen, cNorm h (some p)) ∈ W3_spin10 := W3_spin10.sum_mem (fun p _ => W3_spin10.smul_mem _ (hm _ p))
      have n := W3_spin10.neg_mem m
      rw [← eq_neg_of_add_eq_zero_right (cNorm_abs h)] at n
      have a := (W3_spin10.smul_mem_iff (by norm_num : (3:ℝ) ≠ 0)).mp n
      unfold cNorm at a; rw [e] at a; exact (W3_spin10.smul_mem_iff nh).mp a
    · exact hm i p
end Spin10InstantonComplex
