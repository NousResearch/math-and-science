import Lemmas.Q4SparseG0B2Tail
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def lastRows := w2.drop 40
checkRowRange lastOK from lastRows using q size 8 batches 10
private theorem htail : w.all q = true := splitAll 40 s0 (splitAll 40 s1 (splitAll 40 s2 lastOK))
private theorem hz : z.all q = true := splitAll 512 front (splitAll 96 k0 (splitAll 64 k1 (splitAll 48 k2 htail)))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk MG0.check
theorem closed : deletedOK 2 := laneClose 2 xs rs d hxs hrs (by rw [← MG0.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
