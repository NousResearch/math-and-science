import Lemmas.CubicPairsA
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pair4 : ∀ i : Fin 8, chk2 4 i = true := by decide +kernel
theorem pair5 : ∀ i : Fin 8, chk2 5 i = true := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
