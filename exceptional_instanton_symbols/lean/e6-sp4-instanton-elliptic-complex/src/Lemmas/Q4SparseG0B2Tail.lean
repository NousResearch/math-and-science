import Lemmas.Q4SparseG0B2Mid
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def y := w.drop 120
def w1 := w.drop 40
def w2 := w1.drop 40
theorem s0 : (w.take 40).all q = true := by decide +kernel
theorem s1 : (w1.take 40).all q = true := by decide +kernel
theorem s2 : (w2.take 40).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
