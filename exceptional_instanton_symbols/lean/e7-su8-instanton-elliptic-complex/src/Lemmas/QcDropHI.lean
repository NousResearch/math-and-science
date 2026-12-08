import Lemmas.QcDropA
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
drop_cert certH 22231123 108 5
drop_cert certI 22331122 91 22
theorem ranksHI : qcRepRank true (qcDec 22231123) = 108 ∧ qcRepRank true (qcDec 22331122) = 91 := by
  refine ⟨certH ?_,certI ?_⟩ <;> exact full_transport _ _ full113 (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.Drop
