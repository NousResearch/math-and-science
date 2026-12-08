import Lemmas.Q4G5Mid40
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B40
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def v := u.drop 144
checkRowRange upperCert from (u.take 144) using q size 8 batches 17
theorem upper (h : v.all q = true) : u.all q = true := splitAll 144 upperCert h
end E6Sp4InstantonComplex.Q4Replay.Lane.B40
