import Lemmas.Q4KernelWindowCommands
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option trace.profiler true in
theorem full48first : q4FastFineWindow false 48 4 = 200 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay
