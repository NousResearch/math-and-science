import Lemmas.TrCert
namespace E7Su8InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
theorem trLitH (g : Fin 7) : ∀ i j, trCheck ⟨49+g.val,by omega⟩ i j = true := by fin_cases g <;> decide +kernel
end E7Su8InstantonComplex
