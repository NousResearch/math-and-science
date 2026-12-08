import Lemmas.Q4Deleted16Lower3
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def g := f.drop 16
def h := g.drop 16
private theorem hA : (f.take 16).all q = true := by decide +kernel
private theorem hB : (g.take 16).all q = true := by decide +kernel
theorem lower4 (h' : h.all q = true) : f.all q = true := splitAll 16 hA (splitAll 16 hB h')
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
