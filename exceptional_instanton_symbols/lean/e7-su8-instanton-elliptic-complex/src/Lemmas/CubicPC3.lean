import Lemmas.CubicPC0
namespace E7Su8InstantonComplex.CubicCert
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem pairChk3 : ∀ i : Fin 8, pchk 3 i = true := by decide +kernel
end E7Su8InstantonComplex.CubicCert
