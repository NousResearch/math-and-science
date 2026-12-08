import Lemmas.Q4Deleted30Rows
namespace E6Sp4InstantonComplex.Q4Replay.G3Thirty
open Lane
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def d : Data := eval% mkData rs
set_option trace.profiler true in
theorem hn : count d rs.length = deletedRanks 30 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.G3Thirty
