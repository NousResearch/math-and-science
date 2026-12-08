import Lemmas.TrTable
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
theorem trLitF (g : Fin 4) : ∀ i j, trCheck ⟨20+g.val,by omega⟩ i j = true := by
  simp_rw [←tblFast_eq]; fin_cases g <;> decide +kernel
end E6Sp4InstantonComplex
