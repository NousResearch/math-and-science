import Lemmas.Q4Deleted30Data
namespace E6Sp4InstantonComplex.Q4Replay.G3Thirty
open Lane
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def z := rs.zipIdx
def q := chk d
def a := z.drop 256
def b := a.drop 256
def c := b.drop 128
def e := c.drop 128
set_option trace.profiler true in
theorem h0 : (z.take 256).all q = true := by decide +kernel
set_option trace.profiler true in
theorem h1 : (a.take 256).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.G3Thirty
