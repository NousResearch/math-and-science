import Lemmas.TransportCertDefs
namespace E6Su6Sp1InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
theorem trOKB : ∀ (n : Fin 10), ∀ i j, trOK ⟨10+n.val,by omega⟩ i j = true := by intro n; fin_cases n <;> decide +kernel
end E6Su6Sp1InstantonComplex
