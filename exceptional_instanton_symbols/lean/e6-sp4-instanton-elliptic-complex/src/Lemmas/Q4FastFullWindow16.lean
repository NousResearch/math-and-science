import Lemmas.Q4FastFineWinBridge
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option Elab.async false
private def q4FastFine16 : Prop := q4FastFineWindow false 16 16 = 449
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
private theorem h16 : q4FastFine16 := by unfold q4FastFine16; decide +kernel
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem q4Fast_full_window16 : Q4Fine.window false 16 16 = 449 := by rw [←q4Fast_fine_window_eq]; exact h16
end E6Sp4InstantonComplex.Q4Replay
