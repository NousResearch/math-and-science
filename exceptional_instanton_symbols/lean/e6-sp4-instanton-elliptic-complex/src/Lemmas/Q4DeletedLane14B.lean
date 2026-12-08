import Lemmas.Q4DeletedLane14A
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B14
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def y := (z.drop 256).drop 256
theorem part32_0 : (y.take 32).all q = true := by decide +kernel
theorem part32_1 : ((y.drop 32).take 32).all q = true := by decide +kernel
theorem part32_2 : ((y.drop 64).take 32).all q = true := by decide +kernel
theorem part32_3 : ((y.drop 96).take 32).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B14
