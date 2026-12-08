import Lemmas.Q4Full48First
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false
private theorem h52 : q4FastFineWindow false 52 4 = 78 := by decide +kernel
private theorem h56 : q4FastFineWindow false 56 4 = 92 := by decide +kernel
attribute [local irreducible] q4FastFineWindow
theorem full48middle : q4FastFineWindow false 52 4 = 78 ∧ q4FastFineWindow false 56 4 = 92 := ⟨h52,h56⟩
end E6Sp4InstantonComplex.Q4Replay
