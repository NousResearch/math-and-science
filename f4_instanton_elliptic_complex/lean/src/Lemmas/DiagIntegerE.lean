import Lemmas.DiagonalIntegerModel
namespace F4InstantonComplex.FrameCert.Diag
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem gradesE (i : Fin 4) : allOK (16+i.val) = true := by fin_cases i <;> decide +kernel
end F4InstantonComplex.FrameCert.Diag
