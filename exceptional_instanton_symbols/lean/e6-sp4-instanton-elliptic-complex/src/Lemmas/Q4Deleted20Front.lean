import Lemmas.Q4Deleted20Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B20
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def t := z.drop 256
def u := t.drop 256
def v := u.drop 96
private theorem h0 : (z.take 256).all q = true := by decide +kernel
private theorem h1 : (t.take 256).all q = true := by decide +kernel
private theorem h2 : (u.take 96).all q = true := by decide +kernel
theorem front (h : v.all q = true) : z.all q = true := splitAll 256 h0 (splitAll 256 h1 (splitAll 96 h2 h))
end E6Sp4InstantonComplex.Q4Replay.Lane.B20
