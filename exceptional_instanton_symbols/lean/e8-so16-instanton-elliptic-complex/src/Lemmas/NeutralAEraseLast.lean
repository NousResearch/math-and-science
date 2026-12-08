import Lemmas.NeutralAPiv0
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
theorem ea4 : erasedA 136 34 := by decide +kernel
theorem ea5 : erasedA 170 34 := by decide +kernel
theorem ea6 : erasedA 204 34 := by decide +kernel
theorem ea7 : erasedA 238 34 := by decide +kernel
theorem erasedLast : erasedA 136 34 ∧ erasedA 170 34 ∧ erasedA 204 34 ∧ erasedA 238 34 := ⟨ea4,ea5,ea6,ea7⟩
end E8So16InstantonComplex.Neutral
