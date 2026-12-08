import Lemmas.Q4FastFineWinBridge
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem r9UpperQ372 : q4FastFineWindow false 372 4 = 260 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay
