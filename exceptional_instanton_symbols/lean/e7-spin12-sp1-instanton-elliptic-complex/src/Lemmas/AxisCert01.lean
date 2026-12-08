import Lemmas.AxisTranslateData
namespace E7Spin12Sp1InstantonComplex.AxisTable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
private theorem c0 : cert 0 := by unfold cert; decide +kernel
private theorem c1 : cert 1 := by unfold cert; decide +kernel
theorem c01 : cert 0 ∧ cert 1 := ⟨c0,c1⟩
end E7Spin12Sp1InstantonComplex.AxisTable
