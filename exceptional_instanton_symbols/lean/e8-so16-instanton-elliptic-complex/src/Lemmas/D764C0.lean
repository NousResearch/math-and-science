import Lemmas.D764Tree
namespace E8So16InstantonComplex.D764
open QuarticSparse
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
def checkedBand (i : ℕ) := (band (10*i)).all quick
theorem c0 : checkedBand 0 := by decide +kernel
end E8So16InstantonComplex.D764
