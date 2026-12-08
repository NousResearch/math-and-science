import Lemmas.QcDropA
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
drop_cert certB 11232223 113 0
drop_cert certC 11332222 113 0
theorem ranksBC : qcRepRank true (qcDec 11232223) = 113 ∧ qcRepRank true (qcDec 11332222) = 113 := by
  refine ⟨certB ?_,certC ?_⟩ <;> exact full_transport _ _ full113 (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.Drop
