import Lemmas.QCertFast
namespace E7Spin12Sp1InstantonComplex
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
noncomputable abbrev qcRepRank (d : Bool) (k : List ℤ) := Module.finrank ℂ (qBlock d (repWt d k))
theorem qc_root65_batch : qcRepRank false [0,0,0,0,4,4,0] = 8 ∧ qcRepRank true [0,0,0,0,4,4,0] = 7 ∧ qcRepRank false [0,0,0,0,4,4,2] = 4 ∧ qcRepRank true [0,0,0,0,4,4,2] = 3 ∧ qcRepRank false [0,0,2,2,4,4,0] = 2 ∧ qcRepRank true [0,0,2,2,4,4,0] = 1 ∧ qcRepRank false [0,0,2,2,4,4,2] = 1 ∧ qcRepRank true [0,0,2,2,4,4,2] = 0 ∧ qcRepRank false [2,2,2,2,4,4,0] = 1 ∧ qcRepRank true [2,2,2,2,4,4,0] = 0 := by
  refine ⟨?_,?_,?_,?_,qcert_two,qc_deleted_one,?_,?_,?_,?_⟩ <;> apply qc_fast_block (f:=16) <;> decide +kernel
end E7Spin12Sp1InstantonComplex
