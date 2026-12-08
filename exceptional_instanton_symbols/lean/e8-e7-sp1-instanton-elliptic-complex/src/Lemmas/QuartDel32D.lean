import Lemmas.QuartDel32DF
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem d4 : valid true (ent 28) := by delF 28
private theorem d5 : valid true (ent 29) := by delF 29
private theorem d6 : valid true (ent 30) := by delF 30
private theorem d7 : valid true (ent 31) := by delF 31
attribute [local irreducible] upper ent
theorem upD (i : Fin 8) : valid true (ent (24+i.val)) := by fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5 | exact d6 | exact d7
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
