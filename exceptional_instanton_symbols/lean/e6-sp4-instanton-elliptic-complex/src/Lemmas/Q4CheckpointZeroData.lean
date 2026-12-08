import Lemmas.Q4DeletedReplay
import Lemmas.Q4CheckpointPacked
import Mathlib.Tactic.Eval
namespace E6Sp4InstantonComplex.Q4Checkpoint
open Q4Replay ThreeEC
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
set_option Elab.async false
def deletedPayload0 : Payload := eval% payload 1024 ((bucket 0).map (fastRow true))
def deletedCheck0 (i : ℕ) := checkAt deletedPayload0 1024 (fastRow true) (bucket 0) i
set_option trace.profiler true in
set_option trace.profiler.threshold 100 in
theorem deletedWindow288 : (List.range' 288 8).all deletedCheck0 = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Checkpoint
