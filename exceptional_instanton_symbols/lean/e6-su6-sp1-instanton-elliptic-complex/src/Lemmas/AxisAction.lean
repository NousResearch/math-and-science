import Lemmas.AxisData
import Lemmas.TransportAlt
namespace E6Su6Sp1InstantonComplex
noncomputable section
private theorem injA : ∀ q i j, axisPerm q i = axisPerm q j → i = j := by decide +kernel
private def p (q : Fin 3) : Equiv.Perm (Fin 40) := Equiv.ofBijective (axisPerm q) ⟨injA q, Finite.surjective_of_injective (injA q)⟩
theorem axis_ne (q : Fin 3) (i : Fin 40) : (axisSign q i : ℂ) ≠ 0 := by simp [axisSign]; split <;> norm_num
def axisE (q : Fin 3) : CV ≃ₗ[ℂ] CV := (LinearEquiv.piCongrRight fun i : Fin 40 => LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 (axisSign q i : ℂ) (axis_ne q i))) ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ (p q).symm
theorem axis_basis (q : Fin 3) (i : Fin 40) : axisE q (cb i) = (axisSign q i : ℂ) • cb (axisPerm q i) := by
  funext j; obtain ⟨k,rfl⟩ := (p q).surjective j
  change (axisSign q ((p q).symm (p q k)) : ℂ) * cb i ((p q).symm (p q k)) = (axisSign q i : ℂ) * cb (p q i) (p q k)
  rw [Equiv.symm_apply_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]
  split <;> simp_all

theorem axis_single (q : Fin 3) (i : Fin 40) : cpull1 (axisE q) (Pi.single (axisPerm q i) 1) = (axisSign q i : ℂ) • Pi.single i (1:ℂ) := by
  funext j
  change cb.constr ℂ (Pi.single (axisPerm q i) 1 : CV) (axisE q (cb j)) = _
  rw [axis_basis,map_smul,Module.Basis.constr_basis]
  change (axisSign q j : ℂ) * (Pi.single (p q i) 1 : CV) (p q j) = (axisSign q i : ℂ) * (Pi.single i 1 : CV) j
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]
  split <;> simp_all
end
end E6Su6Sp1InstantonComplex
