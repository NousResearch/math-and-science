import Lemmas.FrameIntegerTriple
namespace F4InstantonComplex
private abbrev QMat := Matrix (IncTuple 3) (IncTuple 3) ℚ
private abbrev RMat := Matrix (IncTuple 3) (IncTuple 3) ℝ
private noncomputable def lift3 (A : QMat) : RMat := fun i j => (A i j : ℝ) * tripleScale j / tripleScale i
private theorem scalenz (p : IncTuple 3) : tripleScale p ≠ 0 := ne_of_gt (mul_pos (mul_pos (FrameCert.scale_pos _) (FrameCert.scale_pos _)) (FrameCert.scale_pos _))
private theorem lift3_mul (A B : QMat) : lift3 (A*B) = lift3 A * lift3 B := by
  ext i j; simp only [lift3,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; field_simp [scalenz]
private theorem frame3_mat_lift : LinearMap.toMatrix (fbasis 3).toBasis (fbasis 3).toBasis frame3 = lift3 ratFrame3 := by
  ext i j; rw [frameMat_entry]; apply (eq_div_iff (scalenz i)).mpr; rw [mul_comm]; exact frame3_rat_entry i j
private theorem lift3_sub (A B : QMat) : lift3 (A-B) = lift3 A - lift3 B := by ext i j; simp only [lift3,Matrix.sub_apply,Rat.cast_sub]; ring
private theorem lift3_smul (c : ℚ) (A : QMat) : lift3 (c • A) = (c:ℝ) • lift3 A := by ext i j; simp only [lift3,Matrix.smul_apply,smul_eq_mul,Rat.cast_mul]; ring
private theorem cubicMap (A : QMat) (L : Form 3 →ₗ[ℝ] Form 3) (b : Module.Basis (IncTuple 3) ℝ (Form 3)) (e : LinearMap.toMatrix b b L = lift3 A) (h : (32:ℚ) • (A*A) - A*(A*A) = (192:ℚ) • A) : (32:ℝ) • (L.comp L) - L.comp (L.comp L) = (192:ℝ) • L := by
  apply (LinearMap.toMatrix b b).injective
  simp only [map_sub,map_smul,LinearMap.toMatrix_comp b b b,e]
  simpa only [lift3_sub,lift3_smul,lift3_mul,Rat.cast_ofNat] using congrArg lift3 h
private theorem app_cubic (L : Form 3 →ₗ[ℝ] Form 3) (h : (32:ℝ) • (L.comp L) - L.comp (L.comp L) = (192:ℝ) • L) (x : Form 3) : (32:ℝ) • L (L x) - L (L (L x)) = (192:ℝ) • L x := by
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply] using LinearMap.congr_fun h x
attribute [local irreducible] frame3 ratFrame3 lift3
theorem frame3_cubic_transfer (A : QMat) (e : A = ratFrame3) (h : (32:ℚ) • (A*A) - A*(A*A) = (192:ℚ) • A) (x : Form 3) : (32:ℝ) • frame3 (frame3 x) - frame3 (frame3 (frame3 x)) = (192:ℝ) • frame3 x := by
  have t := frame3_mat_lift.trans (congrArg lift3 e.symm)
  exact app_cubic frame3 (cubicMap A frame3 (fbasis 3).toBasis (by exact t) (by exact h)) x
end F4InstantonComplex
