import Lemmas.Q4DeletedG2Rank
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B58
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 58
def rs : List ThreeEC.Row := eval% xs.map (q4FastPackedRow true)
theorem hxs : bucket 58 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B58
