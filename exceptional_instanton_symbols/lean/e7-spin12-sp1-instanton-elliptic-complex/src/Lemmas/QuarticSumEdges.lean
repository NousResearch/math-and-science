import Lemmas.QuarticSumAssembly
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem edgeChecks : sectionSum false 0 15625 = 496 ∧ sectionSum true 0 15625 = 496 ∧ sectionSum false 62500 15625 = 496 ∧ sectionSum true 62500 15625 = 465 := by decide +kernel
end E7Spin12Sp1InstantonComplex.QuarticSumBits
