import Lemmas.TrCertDefs
namespace E7Spin12Sp1InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
theorem trFf (g : Fin 6) : ∀ i j, trCheck ⟨30+g.val,by omega⟩ i j = true := by fin_cases g <;> decide +kernel
end E7Spin12Sp1InstantonComplex
