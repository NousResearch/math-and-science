import Lemmas.Q4G5Data44
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B44 Lane.MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
checkRowRange tail44 from t using q size 8 batches 35
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check
theorem deleted44 : deletedOK 44 := laneClose 44 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact front tail44) hn
end E6Sp4InstantonComplex.Q4Replay
