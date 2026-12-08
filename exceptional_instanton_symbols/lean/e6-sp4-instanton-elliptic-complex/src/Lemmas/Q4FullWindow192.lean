import Lemmas.Q4KernelQuarter196
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
full_quarter_cert quarter200 200
full_quarter_cert quarter204 204
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem fullWindow192 : Q4Fine.window false 192 16 = 599 := window_of_four (a:=192) (s:=282) (t:=167) (u:=64) (v:=86) quarter192 quarter196 quarter200 quarter204
end E6Sp4InstantonComplex.Q4Replay
