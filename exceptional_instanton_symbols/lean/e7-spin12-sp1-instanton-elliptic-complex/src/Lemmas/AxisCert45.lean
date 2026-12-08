import Lemmas.AxisTranslateData
namespace E7Spin12Sp1InstantonComplex.AxisTable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
private theorem c4 : cert 4 := by unfold cert; decide +kernel
private theorem c5 : cert 5 := by unfold cert; decide +kernel
theorem c45 : cert 4 ∧ cert 5 := ⟨c4,c5⟩
end E7Spin12Sp1InstantonComplex.AxisTable
