import Lemmas.Q4SparseG6B50Mid
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B50
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def w := v.drop 80
def x := w.drop 64
checkRowRange m0 from (v.take 80) using q size 8 batches 9
end E6Sp4InstantonComplex.Q4Replay.Lane.B50
