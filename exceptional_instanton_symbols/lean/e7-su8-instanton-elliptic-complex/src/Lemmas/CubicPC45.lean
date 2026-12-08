import Lemmas.CubicPC0
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pairChk4 : ∀ i : Fin 8, pchk 4 i = true := by decide +kernel
theorem pairChk5 : ∀ i : Fin 8, pchk 5 i = true := by decide +kernel
end E7Su8InstantonComplex.CubicCert
