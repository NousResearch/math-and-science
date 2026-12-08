import Lemmas.Q4SparseG0B6Mid
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B6
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange tailOK from w using q size 8 batches 23
private theorem hz : z.all q = true := splitAll 512 front (splitAll 96 k0 (splitAll 64 k1 (splitAll 48 k2 tailOK)))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk MG0.check
theorem closed : deletedOK 6 := laneClose 6 xs rs d hxs hrs (by rw [← MG0.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B6
