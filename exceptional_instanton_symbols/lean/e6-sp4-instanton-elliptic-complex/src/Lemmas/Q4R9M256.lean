import Lemmas.Q4R9M256A
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
full_quarter_cert r9MQ264 264
full_quarter_cert r9MQ268 268
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem r9M256 : Q4Fine.window false 256 16 = 842 := window_of_four (a:=256) (s:=334) (t:=248) (u:=155) (v:=105) r9MQ256 r9MQ260 r9MQ264 r9MQ268
end E6Sp4InstantonComplex.Q4Replay
