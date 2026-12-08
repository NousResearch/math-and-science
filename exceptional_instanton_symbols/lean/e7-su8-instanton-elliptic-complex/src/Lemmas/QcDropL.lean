import Lemmas.QcDropA
import Lemmas.QcRank283
namespace E7Su8InstantonComplex.QcPacked.Drop
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768
set_option Elab.async false
drop_cert certL 22221223 278 5
theorem rankL : qcRepRank true (qcDec 22221223) = 278 := certL (full_transport _ _ full283 (by decide +kernel))
end E7Su8InstantonComplex.QcPacked.Drop
