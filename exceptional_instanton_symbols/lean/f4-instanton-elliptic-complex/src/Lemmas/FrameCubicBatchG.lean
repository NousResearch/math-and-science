import Lemmas.FrameCubicPack
namespace F4InstantonComplex.FrameCert
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem cubic_batchG (i : Fin 4) : cubicPackTest (24+i.val) = true := by fin_cases i <;> decide +kernel
end F4InstantonComplex.FrameCert
