import Lemmas.Q4DeletedLane14Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B14
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def q := chk d
def z := rs.zipIdx
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem h0 : (z.take 256).all q = true := by decide +kernel
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem h1 : ((z.drop 256).take 256).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B14
