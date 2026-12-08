import Lemmas.FrameTripleRat
namespace F4InstantonComplex
open FrameCert
theorem grade_cut (p : IncTuple 3) (a : Fin 3) : grade p = deg (p.val a) ^^^ grade (cut p a) := by
  rw [grade_pair]; have g : grade p = deg (p.val 0) ^^^ deg (p.val 1) ^^^ deg (p.val 2) := by simp [grade,deg,List.ofFn_succ]
  rw [g]; fin_cases a <;> simp only [cut,Function.comp_apply] <;> change _ = _ ^^^ (_ ^^^ _) <;> first | exact Nat.xor_assoc .. | (change _ = deg (p.val 1) ^^^ (deg (p.val 0) ^^^ deg (p.val 2)); ac_rfl) | (change _ = deg (p.val 2) ^^^ (deg (p.val 0) ^^^ deg (p.val 1)); ac_rfl)
theorem rat3_cross (p q : IncTuple 3) (h : grade p ≠ grade q) : ratFrame3 p q = 0 := by
  apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro a _; split
  next e => have n : grade (cut p a) ≠ grade (cut q b) := fun z => h (by rw [grade_cut p a,grade_cut q b,e,z]); rw [rat_cross _ _ n,mul_zero]
  next => rfl
theorem frame3_trace_rational : LinearMap.trace ℝ (Form 3) ((32 : ℝ) • frame3 - frame3.comp frame3) = ((∑ p : IncTuple 3, (32 * ratFrame3 p p - ∑ q : IncTuple 3, ratFrame3 p q * ratFrame3 q p) : ℚ) : ℝ) := by
  let b := (fbasis 3).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, map_sub, map_smul, LinearMap.toMatrix_comp b b b, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,b,frameMat_entry,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat]
  have sp (j : IncTuple 3) : tripleScale j ≠ 0 := ne_of_gt (mul_pos (mul_pos (scale_pos _) (scale_pos _)) (scale_pos _))
  have ent (i j : IncTuple 3) : frame3 (formUnit j) i = (ratFrame3 i j:ℝ) * tripleScale j / tripleScale i := (eq_div_iff (sp _)).mpr (by rw [mul_comm]; exact frame3_rat_entry i j)
  apply Finset.sum_congr rfl; intro p _; congr 1
  · rw [ent]; field_simp [sp]
  · apply Finset.sum_congr rfl; intro q _; rw [ent,ent]; field_simp [sp]
end F4InstantonComplex
