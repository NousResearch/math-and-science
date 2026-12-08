import Lemmas.AxisPull
import Lemmas.AxisMoves
namespace E8E7Sp1InstantonComplex
noncomputable section
private def axDiag (q : Fin 9) : CV →ₗ[ℂ] CV where
  toFun x j := (axSign q j:ℂ)*x j
  map_add' x y := by funext j; simp [mul_add]
  map_smul' c x := by funext j; simp [mul_left_comm]
private theorem axDiagInv (q : Fin 9) : Function.Involutive (axDiag q) := by
  intro x; funext j; change (axSign q j:ℂ)*((axSign q j:ℂ)*x j) = x j
  unfold axSign; split <;> simp
private def axPerm (q : Fin 9) := Equiv.ofBijective (axMove q) (axMoveInv q).bijective
def axLin (q : Fin 9) := (LinearEquiv.ofInvolutive (axDiag q) (axDiagInv q)) ≪≫ₗ (LinearEquiv.funCongrLeft ℂ ℂ (axPerm q).symm)
theorem axLinCb (q : Fin 9) (i : Fin 112) : axLin q (AxisCb i) = (axSign q i:ℂ) • AxisCb (axMove q i) := by
  funext j; obtain ⟨l,rfl⟩ := (axPerm q).surjective j
  change (axSign q ((axPerm q).symm (axPerm q l)):ℂ) * AxisCb i ((axPerm q).symm (axPerm q l)) = (axSign q i:ℂ) * AxisCb (axPerm q i) (axPerm q l)
  simp only [Equiv.symm_apply_apply,Pi.basisFun_apply,Pi.single_apply,Equiv.apply_eq_iff_eq]; split_ifs with h <;> simp_all
theorem axPullLine (q : Fin 9) (m : Fin 112) : AxisPull1 (axLin q) (axis (axMove q m)) = (axSign q m:ℂ) • axis m := by
  funext j
  change (AxisCb.constr ℂ (axis (axMove q m))) (axLin q (AxisCb j)) = _
  rw [axLinCb,LinearMap.map_smul,Module.Basis.constr_basis]
  simp only [axis, Pi.smul_apply,Pi.single_apply,smul_eq_mul,(axMoveInv q).injective.eq_iff]; split_ifs <;> simp_all
end
end E8E7Sp1InstantonComplex
