import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem part1 (b : Fin 24) : ∀ i : Fin 42, test (2016+42*b.val+i.val) := by fin_cases b <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
