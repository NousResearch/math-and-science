import Lemmas.PackedHighInput324
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem high_deleted_324 : Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,0,0,2])) = 324 := high_block_rank _ _ high_input_324 (f:=800) (by decide +kernel)
end E7Spin12Sp1InstantonComplex.PackedFour
