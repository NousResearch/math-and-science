import Lemmas.Q4SparseG0Near
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def a := x.drop 64
def b := a.drop 32
checkRowRange a0 from (a.take 32) using q size 4 batches 7
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B0
