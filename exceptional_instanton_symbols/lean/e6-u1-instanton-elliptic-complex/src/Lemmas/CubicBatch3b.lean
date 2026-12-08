import Lemmas.CubicLiteralBridge
namespace E6InstantonComplex.RCSparse
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem cb3b : ∀ g : Fin 7, ∀ i : Fin 54, testU ((45+g.val)*54+i.val) = true := by intro g; fin_cases g <;> decide +kernel
end E6InstantonComplex.RCSparse
