import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem part2a : ∀ i : Fin 504, test (3024+i.val) := by decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
