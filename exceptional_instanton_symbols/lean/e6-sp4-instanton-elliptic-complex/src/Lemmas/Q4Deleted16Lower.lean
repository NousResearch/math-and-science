import Lemmas.Q4Deleted16Middle
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def tail0 := (v.drop 64).drop 64
def tail1 := tail0.drop 32
def tail2 := tail1.drop 32
private theorem hC : (tail0.take 32).all q = true := by decide +kernel
private theorem hD : (tail1.take 32).all q = true := by decide +kernel
theorem lower (h : tail2.all q = true) : tail0.all q = true := splitAll 32 hC (splitAll 32 hD h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
