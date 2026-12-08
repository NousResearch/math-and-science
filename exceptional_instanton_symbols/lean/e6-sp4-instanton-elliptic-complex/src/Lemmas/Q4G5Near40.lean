import Lemmas.Q4G5Upper40
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B40
open MG0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def w := v.drop 32
private theorem h0 : (v.take 4).all q = true := by decide +kernel
private theorem h1 : ((v.drop 4).take 4).all q = true := by decide +kernel
private theorem h2 : ((v.drop 8).take 24).all q = true := by decide +kernel
theorem nearEnd (h : w.all q = true) : v.all q = true := splitAll 4 h0 (splitAll 4 h1 (splitAll 24 h2 h))
end E6Sp4InstantonComplex.Q4Replay.Lane.B40
