import Lemmas.CubicPairsA
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pair6 : ∀ i : Fin 8, chk2 6 i = true := by decide +kernel
theorem pair7 : ∀ i : Fin 8, chk2 7 i = true := by decide +kernel
theorem pair8 : ∀ i : Fin 5, chk2 8 i = true := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
