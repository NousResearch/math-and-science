import Lemmas.Q4DeletedLane
namespace E6Sp4InstantonComplex.Q4Replay.G3Thirty
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 30
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
set_option trace.profiler true in
theorem hxs : bucket 30 = xs := by decide +kernel
set_option trace.profiler true in
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.G3Thirty
