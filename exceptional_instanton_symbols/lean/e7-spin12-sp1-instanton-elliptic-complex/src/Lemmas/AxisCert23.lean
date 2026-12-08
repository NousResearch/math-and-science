import Lemmas.AxisTranslateData
namespace E7Spin12Sp1InstantonComplex.AxisTable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
private theorem c2 : cert 2 := by unfold cert; decide +kernel
private theorem c3 : cert 3 := by unfold cert; decide +kernel
theorem c23 : cert 2 ∧ cert 3 := ⟨c2,c3⟩
end E7Spin12Sp1InstantonComplex.AxisTable
