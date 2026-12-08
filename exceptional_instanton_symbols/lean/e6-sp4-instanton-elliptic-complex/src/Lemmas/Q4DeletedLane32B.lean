import Lemmas.Q4DeletedLane32A
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B32
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def y := (z.drop 256).drop 256
theorem h2 : (y.take 128).all q = true := by decide +kernel
theorem h3 : ((y.drop 128).take 128).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B32
