import Lemmas.WedgeGramDotReplay
namespace E6InstantonComplex.WGPacked.Q
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem grade08 : test (matrix 8) = true := by
  rw [matrix_eq]; change smallCheck 8 = true; decide +kernel
end E6InstantonComplex.WGPacked.Q
