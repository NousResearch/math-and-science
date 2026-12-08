import Lemmas.FourSyzygyMerge
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem fPart21 (j : Fin 3) : ∀ i : Fin 7, testFast (8757+7*j.val+i.val) := by fin_cases j <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
