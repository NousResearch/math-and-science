import Lemmas.Q4SparseG6B52Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B52
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange f1 from (t.take 128) using q size 32 batches 3
checkRowRange f2 from (u.take 80) using q size 16 batches 4
def w := v.drop 64
checkRowRange m0 from (v.take 64) using q size 8 batches 7
end E6Sp4InstantonComplex.Q4Replay.Lane.B52
