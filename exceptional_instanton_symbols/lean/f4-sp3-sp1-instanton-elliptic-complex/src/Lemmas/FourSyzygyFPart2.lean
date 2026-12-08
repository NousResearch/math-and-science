import Lemmas.FourSyzygyMerge
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem fPart2 (j : Fin 12) : ∀ i : Fin 84, testFast (5040+84*j.val+i.val) := by fin_cases j <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
