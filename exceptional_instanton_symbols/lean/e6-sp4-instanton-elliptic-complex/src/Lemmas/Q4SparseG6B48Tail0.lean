import Lemmas.Q4SparseG6B48Mid
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B48
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def yy := xx.drop 32
def yz := yy.drop 16
checkRowRange m3a from (yy.take 16) using q size 4 batches 3
end E6Sp4InstantonComplex.Q4Replay.Lane.B48
