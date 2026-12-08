import Lemmas.Q4DeletedLane34Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B34
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def a := (z.drop 256).drop 256
def b := a.drop 128
def c := b.drop 128
def e := c.drop 96
def g := e.drop 32
theorem h2 : (a.take 128).all q = true := by decide +kernel
theorem h3 : (b.take 128).all q = true := by decide +kernel
theorem h4 : (c.take 96).all q = true := by decide +kernel
theorem h5 : (e.take 32).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B34
