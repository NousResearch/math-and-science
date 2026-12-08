import Lemmas.Q4DeletedLane
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B8
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 8
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% mkData rs
theorem hxs : bucket 8 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 8 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B8
