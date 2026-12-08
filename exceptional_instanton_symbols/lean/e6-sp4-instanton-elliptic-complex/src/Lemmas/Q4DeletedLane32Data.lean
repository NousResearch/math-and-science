import Lemmas.Q4DeletedLane
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B32
open Lane
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 32
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
theorem hxs : bucket 32 = xs := by decide +kernel
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem hn : count d rs.length = deletedRanks 32 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B32
