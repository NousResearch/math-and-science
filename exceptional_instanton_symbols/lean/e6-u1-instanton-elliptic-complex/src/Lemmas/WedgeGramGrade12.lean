import Lemmas.WedgeGramDotReplay
namespace E6InstantonComplex.WGPacked.Q
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem grade12 : test (matrix 12) = true := by decide +kernel
end E6InstantonComplex.WGPacked.Q
