import Lemmas.CubNumFDLow
import Lemmas.CubNumFQ2
import Lemmas.CubNumFQ3
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem fullDel : idealDim false 3 false = 15120 ∧ idealDim false 3 true = 14984 := ⟨of_seg (glue fhalf0 (glue zf2 zf3)),of_seg (glue dhalf0 (glue zd2 zd3))⟩
end E8E7Sp1InstantonComplex.CubNum
