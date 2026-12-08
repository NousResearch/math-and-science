import Lemmas.Q4SparseG6B48Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B48
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def w := v.drop 96
def x := w.drop 80
def y := x.drop 64
checkRowRange m0 from (v.take 96) using q size 16 batches 5
end E6Sp4InstantonComplex.Q4Replay.Lane.B48
