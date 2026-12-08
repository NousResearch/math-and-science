import Lemmas.Q4G5Upper40
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B40
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def j := (v.drop 32).drop 56
private theorem h0 : ((v.drop 32).take 28).all q = true := by decide +kernel
private theorem h1 : ((v.drop 60).take 28).all q = true := by decide +kernel
theorem next (h : j.all q = true) : (v.drop 32).all q = true := splitAll 28 h0 (splitAll 28 h1 h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B40
