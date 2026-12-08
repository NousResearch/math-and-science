import Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def centralW := repWt false [0,0,0,0,0,0,0]
def centralSrc : List QcRaw := eval% qcSources centralW
theorem central_source_eq : qcSources centralW = centralSrc := by decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
