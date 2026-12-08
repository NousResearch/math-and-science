import Lemmas.NeutralAPiv0
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
theorem ea0 : erasedA 0 34 := by decide +kernel
theorem ea1 : erasedA 34 34 := by decide +kernel
theorem ea2 : erasedA 68 34 := by decide +kernel
theorem ea3 : erasedA 102 34 := by decide +kernel
theorem erasedFirst : erasedA 0 34 ∧ erasedA 34 34 ∧ erasedA 68 34 ∧ erasedA 102 34 := ⟨ea0,ea1,ea2,ea3⟩
end E8So16InstantonComplex.Neutral
