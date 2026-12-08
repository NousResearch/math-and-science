import Lemmas.CubicPC0
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pairChk6 : ∀ i : Fin 8, pchk 6 i = true := by decide +kernel
theorem pairChk7 : ∀ i : Fin 8, pchk 7 i = true := by decide +kernel
end E7Su8InstantonComplex.CubicCert
