import Lemmas.CubicPairs
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def pchk (b i : ℕ) := let g : G := ⟨(i+8*b)%63,by omega⟩; decide (pairs g = (row2 g).map atom)
theorem pairChk0 : ∀ i : Fin 8, pchk 0 i = true := by decide +kernel
end E7Su8InstantonComplex.CubicCert
