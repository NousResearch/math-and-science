import Lemmas.QcDropA
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
drop_cert certD 12221233 113 0
drop_cert certE 12231223 112 1
theorem ranksDE : qcRepRank true (qcDec 12221233) = 113 ∧ qcRepRank true (qcDec 12231223) = 112 := by
  refine ⟨certD ?_,certE ?_⟩ <;> exact full_transport _ _ full113 (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.Drop
