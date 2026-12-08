import Lemmas.Q4Full448Q1
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full448q2 : q4FastFineWindow false 456 4 = 80 := by decide +kernel
attribute [local irreducible] q4FastFineWindow
theorem full448middle : q4FastFineWindow false 452 4 = 97 ∧ q4FastFineWindow false 456 4 = 80 := ⟨full448q1,full448q2⟩
end E6Sp4InstantonComplex.Q4Replay
