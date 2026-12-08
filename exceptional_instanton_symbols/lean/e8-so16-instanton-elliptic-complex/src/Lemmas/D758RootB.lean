import Lemmas.D758Cartan
namespace E8So16InstantonComplex.D758
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false
theorem group36 : group 36 14 := by intro j; fin_cases j <;> decide +kernel
end E8So16InstantonComplex.D758
