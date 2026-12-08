import Lemmas.PackedHighDigits
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def ix346 : List QcRaw := eval% qcSources (repWt false [0,0,0,0,0,0,2])
theorem high_src_346 : qcSources (repWt false [0,0,0,0,0,0,2]) = ix346 := by decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
