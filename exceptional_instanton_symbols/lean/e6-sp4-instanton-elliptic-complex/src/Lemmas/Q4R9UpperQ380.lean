import Lemmas.Q4FastFineWinBridge
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem r9UpperQ380 : q4FastFineWindow false 380 4 = 106 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay
