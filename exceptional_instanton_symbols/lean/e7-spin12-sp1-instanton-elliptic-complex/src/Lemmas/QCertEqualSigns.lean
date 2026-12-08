import Lemmas.QCertRoot65
namespace E7Spin12Sp1InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem qc_equal_signs : qcRepRank false [2,2,2,2,2,2,2] = 15 ∧ qcRepRank true [2,2,2,2,2,2,2] = 0 := by
  constructor <;> apply qc_fast_block (f:=20) <;> decide +kernel
end E7Spin12Sp1InstantonComplex
