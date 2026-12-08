import Lemmas.RelQuarticCover
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
noncomputable def rPart (a : ℕ) := (List.range' (a*32) 32).all fun j => decide (9072 ≤ j) || rowTest j
theorem rowsA (i : Fin 24) : rPart (i.val+0) = true := by fin_cases i <;> decide +kernel
end F4Sp3Sp1InstantonComplex.RelQ
