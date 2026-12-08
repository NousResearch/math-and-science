import Lemmas.CubicLiteralBridge
namespace E6InstantonComplex.RCSparse
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem cb5 : batchProp 5 := by intro g; fin_cases g <;> decide +kernel
end E6InstantonComplex.RCSparse
