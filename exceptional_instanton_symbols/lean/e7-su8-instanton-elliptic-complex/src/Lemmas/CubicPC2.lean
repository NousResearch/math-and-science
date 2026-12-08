import Lemmas.CubicPC0
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
theorem pairChk2 : ∀ i : Fin 8, pchk 2 i = true := by decide +kernel
end E7Su8InstantonComplex.CubicCert
