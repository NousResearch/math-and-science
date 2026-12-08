import Lemmas.Q4G5Mid42
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B42
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem h0 : ((u.drop 80).take 12).all q = true := by decide +kernel
private theorem h1 : ((u.drop 92).take 1).all q = true := by decide +kernel
private theorem h2 : ((u.drop 93).take 8).all q = true := by decide +kernel
private theorem h3 : ((u.drop 101).take 9).all q = true := by decide +kernel
private theorem h4 : (u.drop 110).all q = true := by decide +kernel
theorem tail : (u.drop 80).all q = true := splitAll 12 h0 (splitAll 1 h1 (splitAll 8 h2 (splitAll 9 h3 h4)))
end E6Sp4InstantonComplex.Q4Replay.Lane.B42
