import Lemmas.Q4KernelWindowCert
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option Elab.async false
private def srcs := eval% windowInputs 160 16
set_option trace.profiler true in
private theorem hsrc : windowInputs 160 16 = srcs := by decide +kernel
set_option trace.profiler true in
private theorem hr : windowCheck srcs = 446 := by decide +kernel
attribute [local irreducible] windowInputs windowCheck Q4Fine.window
theorem fullWindow160 : Q4Fine.window false 160 16 = 446 := window_of_cache hsrc hr
end E6Sp4InstantonComplex.Q4Replay
