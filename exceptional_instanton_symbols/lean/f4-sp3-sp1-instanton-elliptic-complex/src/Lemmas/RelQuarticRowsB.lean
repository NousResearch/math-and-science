import Lemmas.RelQuarticRowsA
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem rowsB (i : Fin 24) : rPart (i.val+24) = true := by fin_cases i <;> decide +kernel
end F4Sp3Sp1InstantonComplex.RelQ
