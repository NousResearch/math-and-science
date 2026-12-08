import Lemmas.FramePairSum
import Lemmas.FrameSymmetric
namespace F4InstantonComplex
open FrameCert
theorem frame2_square_of_cert (H : ∀ p q : IncTuple 2, (∑ r : IncTuple 2, ratFrame p r * ratFrame r q) = 12 * ratFrame p q) : frame2.comp frame2 = (12 : ℝ) • frame2 := by
  let b := (fbasis 2).toBasis
  apply (LinearMap.toMatrix b b).injective
  rw [LinearMap.toMatrix_comp b b b, map_smul]; ext p q
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul, b,frameMat_entry]
  have sp (j : IncTuple 2) : pairScale j ≠ 0 := ne_of_gt (mul_pos (scale_pos _) (scale_pos _))
  have ent (i j : IncTuple 2) : frame2 (formUnit j) i = (ratFrame i j:ℝ) * pairScale j / pairScale i := (eq_div_iff (sp _)).mpr (by rw [mul_comm]; exact frame2_rat_entry i j)
  simp only [ent]; have hh := congrArg (fun z : ℚ => (z:ℝ)) (H p q); simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat] at hh
  calc
    _ = ∑ r : IncTuple 2, ((ratFrame p r:ℝ)*ratFrame r q)*(pairScale q/pairScale p) := by apply Finset.sum_congr rfl; intros; field_simp [sp]
    _ = _ := by rw [← Finset.sum_mul,hh]; ring
end F4InstantonComplex
