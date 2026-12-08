import Lemmas.PackedHighInput242
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem high_full_242 : Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,2,2,0])) = 242 := high_block_rank _ _ high_input_242 (f:=800) (by decide +kernel)
end E7Spin12Sp1InstantonComplex.PackedFour
