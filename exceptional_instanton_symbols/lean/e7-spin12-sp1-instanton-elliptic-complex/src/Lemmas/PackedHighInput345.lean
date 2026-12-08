import Lemmas.PackedHighSource345
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private def codes : List ℕ := eval% ix345.map (packRow ∘ fast true)
def mat345 := codes.map (unpackRow 64)
private theorem he : ix345.map (fast true) = mat345 := by decide +kernel
theorem high_input_345 : batch true (repWt true [0,0,0,0,0,0,-2]) = mat345 := by unfold batch; rw [high_src_345,he]
end E7Spin12Sp1InstantonComplex.PackedFour
