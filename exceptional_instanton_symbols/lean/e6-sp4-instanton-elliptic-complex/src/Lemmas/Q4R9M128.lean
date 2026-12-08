import Lemmas.Q4R9MQ128
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false
full_quarter_cert r9MQ132 132
full_quarter_cert r9MQ136 136
full_quarter_cert r9MQ140 140
attribute [local irreducible] q4FastFineWindow Q4Fine.window
theorem r9M128 : Q4Fine.window false 128 16 = 863 := by
  have h := window_of_four (a := 128) r9MQ128 r9MQ132 r9MQ136 r9MQ140
  exact h
end E6Sp4InstantonComplex.Q4Replay
