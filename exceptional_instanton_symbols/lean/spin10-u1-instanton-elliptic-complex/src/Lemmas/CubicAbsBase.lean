import Lemmas.CubicTranslation
namespace Spin10InstantonComplex
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def cAbs (x y z : CSlot) := (∑ p : RealGen, cVal 0 (some p) x y z) + 3*cVal 0 none x y z
theorem cAbs_on : ∀ x y : CSlot, cAbs x y (x ^^^ y) = 0 := by decide +kernel
end Spin10InstantonComplex
