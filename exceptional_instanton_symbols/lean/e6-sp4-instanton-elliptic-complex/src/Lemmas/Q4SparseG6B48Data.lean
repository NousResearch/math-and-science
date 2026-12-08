import Lemmas.Q4SparseG6B48Base
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B48
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def t := z.drop 512
def u := t.drop 192
def v := u.drop 128
checkRowRange f0 from (z.take 512) using q size 64 batches 7
checkRowRange f1 from (t.take 192) using q size 32 batches 5
checkRowRange f2 from (u.take 128) using q size 16 batches 7
theorem front (h : v.all q = true) : z.all q = true := splitAll 512 f0 (splitAll 192 f1 (splitAll 128 f2 h))
end E6Sp4InstantonComplex.Q4Replay.Lane.B48
