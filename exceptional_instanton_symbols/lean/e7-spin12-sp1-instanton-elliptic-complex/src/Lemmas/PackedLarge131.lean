import Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
theorem large_131 : Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,2,2,2])) = 131 := by
  apply block_rank (f:=400); decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
