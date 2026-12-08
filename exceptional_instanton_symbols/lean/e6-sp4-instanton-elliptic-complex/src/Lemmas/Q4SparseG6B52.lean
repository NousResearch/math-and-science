import Lemmas.Q4SparseG6B52Mid
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B52
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange lastOK from w using q size 4 batches 8
private theorem hz : z.all q = true := splitAll 512 f0 (splitAll 128 f1 (splitAll 80 f2 (splitAll 64 m0 lastOK)))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem closed : deletedOK 52 := laneClose 52 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B52
