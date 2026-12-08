import Lemmas.FourSyzygyMerge
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem fPart3 (j : Fin 12) : ∀ i : Fin 84, testFast (6048+84*j.val+i.val) := by fin_cases j <;> decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
