import Lemmas.CubicPairsA
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pair2 : ∀ i : Fin 8, chk2 2 i = true := by decide +kernel
theorem pair3 : ∀ i : Fin 8, chk2 3 i = true := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
