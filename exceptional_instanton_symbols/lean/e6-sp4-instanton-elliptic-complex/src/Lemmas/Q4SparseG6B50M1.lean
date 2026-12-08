import Lemmas.Q4SparseG6B50M0
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B50
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xx := w.drop 32
def yy := xx.drop 32
checkRowRange m1a from (w.take 32) using q size 8 batches 3
checkRowRange m1b from (xx.take 32) using q size 8 batches 3
end E6Sp4InstantonComplex.Q4Replay.Lane.B50
