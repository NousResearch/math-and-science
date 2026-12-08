import Lemmas.TrTable
import Lemmas.TrLit12
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
theorem trLitD (g : Fin 4) : ∀ i j, trCheck ⟨12+g.val,by omega⟩ i j = true := by
  fin_cases g <;> first | exact trLit12 | (simp_rw [←tblFast_eq]; decide +kernel)
end E6Sp4InstantonComplex
