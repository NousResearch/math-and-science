import Lemmas.CubicPairData
namespace E7Spin12Sp1InstantonComplex.CubicCert
def chk2 (j i : ℕ) := let g : G := ⟨(i+8*j)%69,Nat.mod_lt _ (by decide)⟩; decide (pairs g = (row2 g).map atom)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem pair0 : ∀ i : Fin 8, chk2 0 i = true := by decide +kernel
theorem pair1 : ∀ i : Fin 8, chk2 1 i = true := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
