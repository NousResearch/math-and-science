import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
-- Bounded proof fragments keep each kernel equality small.
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem part2d (j : Fin 12) : ∀ i : Fin 42, test (4536+42*j.val+i.val) := by fin_cases j <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
