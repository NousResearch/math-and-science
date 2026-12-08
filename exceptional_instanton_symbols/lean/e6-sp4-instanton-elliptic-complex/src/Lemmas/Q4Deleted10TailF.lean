import Lemmas.Q4Deleted10TailD
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B10
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
theorem tailDone : (lastRows.drop 32).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B10
