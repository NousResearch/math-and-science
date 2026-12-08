import Lemmas.QCertEqualSigns
namespace E7Spin12Sp1InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem qc_equal_signs_z0 : qcRepRank false [2,2,2,2,2,2,0] = 35 ∧ qcRepRank true [2,2,2,2,2,2,0] = 14 := by
  constructor <;> apply qc_fast_block (f:=40) <;> decide +kernel
end E7Spin12Sp1InstantonComplex
