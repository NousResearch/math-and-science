import Lemmas.Q4FullWindow48
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem h0 : q4FastFineWindow false 304 4 = 129 := by decide +kernel
private theorem h1 : q4FastFineWindow false 308 4 = 77 := by decide +kernel
attribute [local irreducible] q4FastFineWindow
theorem full304first : q4FastFineWindow false 304 4 = 129 ∧ q4FastFineWindow false 308 4 = 77 := ⟨h0,h1⟩
end E6Sp4InstantonComplex.Q4Replay
