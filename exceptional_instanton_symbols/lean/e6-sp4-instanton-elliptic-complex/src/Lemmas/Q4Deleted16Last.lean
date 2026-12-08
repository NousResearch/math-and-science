import Lemmas.Q4Deleted16Lower5
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B16
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def end24 := end16.drop 8
private theorem hA : (end16.take 8).all q = true := by decide +kernel
private theorem hB : end24.all q = true := by decide +kernel
theorem last : end16.all q = true := splitAll 8 hA hB
end E6Sp4InstantonComplex.Q4Replay.Lane.B16
