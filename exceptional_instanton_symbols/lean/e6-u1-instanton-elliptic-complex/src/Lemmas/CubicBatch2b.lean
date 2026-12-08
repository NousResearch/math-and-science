import Lemmas.CubicLiteralBridge
namespace E6InstantonComplex.RCSparse
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
set_option Elab.async false
theorem cb2b : ∀ g : Fin 7, ∀ i : Fin 54, testU ((32+g.val)*54+i.val) = true := by
  intro g; fin_cases g <;> decide +kernel
end E6InstantonComplex.RCSparse
