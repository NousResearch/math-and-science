import Lemmas.PackedHighInput346
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem high_full_346 : Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,0,0,2])) = 346 := high_block_rank _ _ high_input_346 (f:=800) (by decide +kernel)
end E7Spin12Sp1InstantonComplex.PackedFour
