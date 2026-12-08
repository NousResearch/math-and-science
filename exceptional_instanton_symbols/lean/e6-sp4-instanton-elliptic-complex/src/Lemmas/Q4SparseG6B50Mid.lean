import Lemmas.Q4SparseG6B50Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B50
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange f1 from (t.take 128) using q size 32 batches 3
checkRowRange f2 from (u.take 96) using q size 16 batches 5
end E6Sp4InstantonComplex.Q4Replay.Lane.B50
