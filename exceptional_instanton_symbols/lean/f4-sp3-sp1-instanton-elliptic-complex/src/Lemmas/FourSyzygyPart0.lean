import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem part0 (b : Fin 8) : ∀ i : Fin 252, test (252*b.val+i.val) := by fin_cases b <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
