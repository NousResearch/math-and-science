import Lemmas.Q4DeletedLane32B
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B32
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def yy := (y.drop 128).drop 128
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem h4 : (yy.take 96).all q = true := by decide +kernel
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem h5 : ((yy.drop 96).take 96).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B32
