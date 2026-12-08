import Lemmas.FrameSupport
namespace F4InstantonComplex
open FrameCert
theorem form_trace {k} (L : Form k →ₗ[ℝ] Form k) : LinearMap.trace ℝ (Form k) L = ∑ p, L (formUnit p) p := by
  let b := EuclideanSpace.basisFun (IncTuple k) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace]; apply Finset.sum_congr rfl; intro p _
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  change b.toBasis.equivFun (L (b p)) p = _
  rw [OrthonormalBasis.coe_toBasis_repr]
  simp [b,EuclideanSpace.basisFun_apply,formUnit,EuclideanSpace.single]
theorem frame2_trace_rational : LinearMap.trace ℝ (Form 2) frame2 = ((∑ p : IncTuple 2, ratFrame p p : ℚ) : ℝ) := by
  rw [form_trace,Rat.cast_sum]; apply Finset.sum_congr rfl; intro p _
  have t := frame2_rat_entry p p
  have nn : pairScale p ≠ 0 := ne_of_gt (mul_pos (scale_pos _) (scale_pos _))
  rw [mul_comm _ (pairScale p)] at t; exact mul_left_cancel₀ nn t
end F4InstantonComplex
