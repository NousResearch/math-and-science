import Lemmas.Q4SparseG6B50Tail
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B50
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange lastOK from zz using q size 4 batches 6
private theorem hz : z.all q = true := splitAll 512 f0 (splitAll 128 f1 (splitAll 96 f2 (splitAll 80 m0 (splitAll 32 m1a (splitAll 32 m1b (splitAll 32 m2 lastOK))))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem closed : deletedOK 50 := laneClose 50 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B50
