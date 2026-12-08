import Lemmas.Q4Deleted16Lower
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def a0 := tail2.drop 16
def a := a0.drop 16
def a1 := a.drop 16
def b := a1.drop 16
private theorem hA0 : (tail2.take 16).all q = true := by decide +kernel
private theorem hA1 : (a0.take 16).all q = true := by decide +kernel
private theorem hB0 : (a.take 16).all q = true := by decide +kernel
private theorem hB1 : (a1.take 16).all q = true := by decide +kernel
theorem lower2 (h : b.all q = true) : tail2.all q = true := splitAll 16 hA0 (splitAll 16 hA1 (splitAll 16 hB0 (splitAll 16 hB1 h)))
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
