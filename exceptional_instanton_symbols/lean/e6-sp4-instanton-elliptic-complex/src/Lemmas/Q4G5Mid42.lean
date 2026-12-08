import Lemmas.Q4G5Front42
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B42
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def u := t.drop 224
checkRowRange midCert from (t.take 224) using q size 8 batches 27
theorem middle (h : u.all q = true) : t.all q = true := splitAll 224 midCert h
end E6Sp4InstantonComplex.Q4Replay.Lane.B42
