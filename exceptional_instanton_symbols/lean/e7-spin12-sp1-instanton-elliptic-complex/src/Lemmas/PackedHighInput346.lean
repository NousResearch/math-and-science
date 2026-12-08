import Lemmas.PackedHighSource346
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private def codes : List ℕ := eval% ix346.map (packRow ∘ fast false)
def mat346 := codes.map (unpackRow 64)
private theorem he : ix346.map (fast false) = mat346 := by decide +kernel
theorem high_input_346 : batch false (repWt false [0,0,0,0,0,0,2]) = mat346 := by unfold batch; rw [high_src_346,he]
end E7Spin12Sp1InstantonComplex.PackedFour
