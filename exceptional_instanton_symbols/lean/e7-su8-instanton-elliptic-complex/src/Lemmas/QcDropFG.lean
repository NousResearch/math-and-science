import Lemmas.QcDropA
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
drop_cert certF 12331222 108 5
drop_cert certG 22221133 113 0
theorem ranksFG : qcRepRank true (qcDec 12331222) = 108 ∧ qcRepRank true (qcDec 22221133) = 113 := by
  refine ⟨certF ?_,certG ?_⟩ <;> exact full_transport _ _ full113 (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.Drop
