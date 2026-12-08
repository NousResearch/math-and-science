import Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem packed_full_75 : Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,0,4,0])) = 75 := by
  apply block_rank (f:=200); decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour
