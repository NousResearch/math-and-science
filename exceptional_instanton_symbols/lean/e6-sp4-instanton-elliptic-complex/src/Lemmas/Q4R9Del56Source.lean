import Lemmas.Q4DeletedG2Rank
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B56
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 56
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
theorem hxs : bucket 56 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B56
