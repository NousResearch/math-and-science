import Lemmas.D758Band
namespace E8So16InstantonComplex.D758
open QuarticSparse
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false
def group (k n : ℕ) := ∀ j : Fin n, band (Fin.ofNat 120 (k+j.val))
theorem group0 : group 0 8 := by intro j; fin_cases j <;> decide +kernel
end E8So16InstantonComplex.D758
