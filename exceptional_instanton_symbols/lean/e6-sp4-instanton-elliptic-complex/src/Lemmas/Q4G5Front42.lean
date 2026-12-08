import Lemmas.Q4G5Data42
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B42
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def t := z.drop 640
checkRowRange prefixCert from (z.take 640) using q size 32 batches 19
theorem front (h : t.all q = true) : z.all q = true := splitAll 640 prefixCert h
end E6Sp4InstantonComplex.Q4Replay.Lane.B42
