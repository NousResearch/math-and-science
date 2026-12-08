import Lemmas.WedgeGramDotReplay
namespace E6InstantonComplex.WGPacked.Q
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem group0 : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (0+i.val))) = true := by intro i; fin_cases i <;> decide +kernel
end E6InstantonComplex.WGPacked.Q
