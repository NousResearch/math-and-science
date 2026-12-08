import Lemmas.TrByRows
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
theorem trLit12 : ∀ i j, trCheck 12 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
end E6Sp4InstantonComplex
