import Lemmas.TrByRows
import Lemmas.TrLit0
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem chk1 : ∀ i j, trCheck 1 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
private theorem chk2 : ∀ i j, trCheck 2 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
private theorem chk3 : ∀ i j, trCheck 3 i j = true := by apply trByRows; intro b; fin_cases b <;> decide +kernel
theorem trLitA (g : Fin 4) : ∀ i j, trCheck (Fin.castAdd 32 g) i j = true := by fin_cases g <;> first | exact trLit0 | exact chk1 | exact chk2 | exact chk3
end E6Sp4InstantonComplex
