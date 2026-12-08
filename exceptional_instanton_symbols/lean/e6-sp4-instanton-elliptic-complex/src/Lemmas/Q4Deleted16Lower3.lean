import Lemmas.Q4Deleted16Lower
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def base := (tail2.drop 32).drop 32
def c := base.drop 16
def e := c.drop 16
def f := e.drop 16
private theorem hA : (base.take 16).all q = true := by decide +kernel
private theorem hB : (c.take 16).all q = true := by decide +kernel
private theorem hC : (e.take 16).all q = true := by decide +kernel
theorem lower3 (h : f.all q = true) : base.all q = true := splitAll 16 hA (splitAll 16 hB (splitAll 16 hC h))
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
