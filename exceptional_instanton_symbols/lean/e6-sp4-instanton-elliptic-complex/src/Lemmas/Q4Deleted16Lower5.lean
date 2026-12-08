import Lemmas.Q4Deleted16Lower4
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def end8 := h.drop 8
def end16 := end8.drop 8
private theorem hA : (h.take 8).all q = true := by decide +kernel
private theorem hB : (end8.take 8).all q = true := by decide +kernel
theorem lower5 (hp : end16.all q = true) : h.all q = true := splitAll 8 hA (splitAll 8 hB hp)
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
