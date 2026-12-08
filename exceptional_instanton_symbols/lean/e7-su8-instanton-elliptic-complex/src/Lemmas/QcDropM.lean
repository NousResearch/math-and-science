import Lemmas.QcDropA
import Lemmas.QcRank283
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768
set_option Elab.async false
drop_cert certM 22231222 261 22
theorem rankM : qcRepRank true (qcDec 22231222) = 261 := certM (full_transport _ _ full283 (by decide +kernel))
end E7Su8InstantonComplex.QcPacked.Drop
