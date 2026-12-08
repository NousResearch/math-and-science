import Lemmas.Q4PackedHalves
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] q4FastFineWindow Q4Fine.window
set_option Elab.async false
private theorem h460 : q4FastFineWindow false 460 4 = 193 := packed_halves 460 2 2 19 174 full460pair full462pair
theorem fullWindow448 : Q4Fine.window false 448 16 = 556 := window_of_four (a:=448) (s:=186) (t:=97) (u:=80) (v:=193) full448q0 full448middle.1 full448middle.2 h460
theorem fullWindowsB : Q4Fine.window false 48 16 = 555 ∧ Q4Fine.window false 304 16 = 532 ∧ Q4Fine.window false 448 16 = 556 := ⟨fullWindow48,fullWindow304,fullWindow448⟩
end E6Sp4InstantonComplex.Q4Replay
