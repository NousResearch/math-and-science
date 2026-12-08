import Lemmas.WedgeGramDotReplay
namespace E6InstantonComplex.WGPacked.Q
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem grade09 : test (matrix 9) = true := by
  rw [matrix_eq]; change smallCheck 9 = true; decide +kernel
end E6InstantonComplex.WGPacked.Q
