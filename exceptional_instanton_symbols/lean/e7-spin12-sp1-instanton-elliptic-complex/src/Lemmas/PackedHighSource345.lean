import Lemmas.PackedHighDigits
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def ix345 : List QcRaw := eval% qcSources (repWt true [0,0,0,0,0,0,-2])
theorem high_src_345 : qcSources (repWt true [0,0,0,0,0,0,-2]) = ix345 := by decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
