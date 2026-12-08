import Lemmas.Q4G5Data46
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B46
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def u := t.drop 288
checkRowRange midCert from (t.take 288) using q size 16 batches 17
theorem middle (h : u.all q = true) : t.all q = true := splitAll 288 midCert h
end E6Sp4InstantonComplex.Q4Replay.Lane.B46
