import Lemmas.PackedHighSource346
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private def codes : List ℕ := eval% ix346.map (packRow ∘ fast true)
def mat324 := codes.map (unpackRow 64)
private theorem he : ix346.map (fast true) = mat324 := by decide +kernel
theorem high_input_324 : batch true (repWt true [0,0,0,0,0,0,2]) = mat324 := by unfold batch; rw [show qcSources (repWt true [0,0,0,0,0,0,2]) = ix346 from high_src_346,he]
end E7Spin12Sp1InstantonComplex.PackedFour
