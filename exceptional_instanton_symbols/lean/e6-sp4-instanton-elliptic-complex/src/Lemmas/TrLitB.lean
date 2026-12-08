import Lemmas.TrByRows
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem h4 : ∀ i j, trCheck 4 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
private theorem h5 : ∀ i j, trCheck 5 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
private theorem h6 : ∀ i j, trCheck 6 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
private theorem h7 : ∀ i j, trCheck 7 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
theorem trLitB (g : Fin 4) : ∀ i j, trCheck ⟨4+g.val,by omega⟩ i j = true := by fin_cases g <;> first | exact h4 | exact h5 | exact h6 | exact h7
end E6Sp4InstantonComplex
