import Lemmas.Q4Full48Middle
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem h60 : q4FastFineWindow false 60 4 = 185 := by decide +kernel
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem fullWindow48 : Q4Fine.window false 48 16 = 555 := window_of_four (a:=48) (s:=200) (t:=78) (u:=92) (v:=185) full48first full48middle.1 full48middle.2 h60
end E6Sp4InstantonComplex.Q4Replay
