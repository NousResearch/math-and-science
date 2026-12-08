import Lemmas.HighestLowCache
namespace E6InstantonComplex.HB.Low
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
set_option Elab.async false
theorem literal_ok : ∀ a b : J, literal a b = cached a b := by intro a; fin_cases a <;> decide +kernel
end E6InstantonComplex.HB.Low
