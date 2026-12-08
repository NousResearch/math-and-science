import Lemmas.TrCert
namespace E7Su8InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem h7 : ∀ i j, trCheck 7 i j = true := by decide +kernel
private theorem h8 : ∀ i j, trCheck 8 i j = true := by decide +kernel
private theorem h9 : ∀ i j, trCheck 9 i j = true := by decide +kernel
private theorem h10 : ∀ i j, trCheck 10 i j = true := by decide +kernel
private theorem h11 : ∀ i j, trCheck 11 i j = true := by decide +kernel
private theorem h12 : ∀ i j, trCheck 12 i j = true := by decide +kernel
private theorem h13 : ∀ i j, trCheck 13 i j = true := by decide +kernel
theorem trLitB (g : Fin 7) : ∀ i j, trCheck ⟨7+g.val,by omega⟩ i j = true := by fin_cases g <;> first | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13
end E7Su8InstantonComplex
