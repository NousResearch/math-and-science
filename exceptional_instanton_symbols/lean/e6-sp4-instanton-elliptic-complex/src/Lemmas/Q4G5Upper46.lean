import Lemmas.Q4G5Mid46
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B46
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def v := u.drop 96
checkRowRange upperCert from (u.take 96) using q size 4 batches 23
theorem upper (h : v.all q = true) : u.all q = true := splitAll 96 upperCert h
end E6Sp4InstantonComplex.Q4Replay.Lane.B46
