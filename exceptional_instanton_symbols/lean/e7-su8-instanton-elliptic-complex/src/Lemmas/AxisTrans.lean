import Lemmas.AxisTest
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem AxisTrans (g : Fin 63) (j : Fin 70) : AxisTestB true g j = true := by revert g j; decide +kernel
end E7Su8InstantonComplex
