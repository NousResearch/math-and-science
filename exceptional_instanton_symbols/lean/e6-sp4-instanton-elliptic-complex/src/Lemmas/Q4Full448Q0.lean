import Lemmas.Q4Full448Middle
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full448q0 : q4FastFineWindow false 448 4 = 186 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay
