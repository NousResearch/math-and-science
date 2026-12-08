import Lemmas.TrCert
namespace E7Su8InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
theorem trLitE (g : Fin 7) : ∀ i j, trCheck ⟨28+g.val,by omega⟩ i j = true := by fin_cases g <;> decide +kernel
end E7Su8InstantonComplex
