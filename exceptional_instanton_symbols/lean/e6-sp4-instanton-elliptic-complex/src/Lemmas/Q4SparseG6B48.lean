import Lemmas.Q4SparseG6B48TailB
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B48
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange lastOK from zz1 using q size 4 batches 3
private theorem hz : z.all q = true := front (splitAll 96 m0 (splitAll 80 m1 (splitAll 32 m2a (splitAll 32 m2b (splitAll 16 m3a (splitAll 16 m3b (splitAll 16 m4a lastOK)))))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem closed : deletedOK 48 := laneClose 48 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B48
