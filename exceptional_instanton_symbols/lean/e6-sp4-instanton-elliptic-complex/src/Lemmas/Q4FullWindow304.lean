import Lemmas.Q4Full312Quarter
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem h316 : q4FastFineWindow false 316 4 = 189 := by decide +kernel
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem fullWindow304 : Q4Fine.window false 304 16 = 532 := window_of_four (a:=304) (s:=129) (t:=77) (u:=137) (v:=189) full304first.1 full304first.2 full312quarter h316
end E6Sp4InstantonComplex.Q4Replay
