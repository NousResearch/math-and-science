import Lemmas.AxisDelete
import Lemmas.AxisOrbit
namespace E7Su8InstantonComplex
noncomputable section
private def AxisDiag (q : Bool) : AxisV →ₗ[ℂ] AxisV where
  toFun x j := (AxisSign q j:ℂ)*x j
  map_add' x y := by funext j; simp [mul_add]
  map_smul' c x := by funext j; simp [mul_left_comm]
private theorem AxisInv (q : Bool) : Function.Involutive (AxisDiag q) := by
  intro x; funext j; change (AxisSign q j:ℂ)*((AxisSign q j:ℂ)*x j) = x j
  unfold AxisSign; split <;> simp
private def AxisPerm (q : Bool) := Equiv.ofBijective (AxisMove q) (Finite.injective_iff_bijective.mp (AxisMoveInj q))
def AxisLin (q : Bool) := (LinearEquiv.ofInvolutive (AxisDiag q) (AxisInv q)) ≪≫ₗ (LinearEquiv.funCongrLeft ℂ ℂ (AxisPerm q).symm)
theorem AxisLinCb (q : Bool) (i : Fin 70) : AxisLin q (AxisCb i) = (AxisSign q i:ℂ) • AxisCb (AxisMove q i) := by
  funext j; obtain ⟨l,rfl⟩ := (AxisPerm q).surjective j
  change (AxisSign q ((AxisPerm q).symm (AxisPerm q l)):ℂ) * AxisCb i ((AxisPerm q).symm (AxisPerm q l)) = (AxisSign q i:ℂ) * AxisCb (AxisPerm q i) (AxisPerm q l)
  simp only [Equiv.symm_apply_apply,Pi.basisFun_apply,Pi.single_apply,Equiv.apply_eq_iff_eq]; split_ifs with h <;> simp_all
end
end E7Su8InstantonComplex
