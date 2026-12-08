import Lemmas.Q4Deleted18Middle
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B18
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def w := v.drop 64
def x := w.drop 64
private theorem hA : (v.take 64).all q = true := by decide +kernel
private theorem hB : (w.take 64).all q = true := by decide +kernel
theorem near (h : x.all q = true) : v.all q = true := splitAll 64 hA (splitAll 64 hB h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B18
