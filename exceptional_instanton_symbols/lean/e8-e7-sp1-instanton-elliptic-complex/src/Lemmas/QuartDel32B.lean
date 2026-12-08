import Lemmas.QuartDel32Forward
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem b0 : valid true (ent 8) := by delF 8
private theorem b1 : valid true (ent 9) := by delF 9
private theorem b2 : valid true (ent 10) := by delF 10
private theorem b3 : valid true (ent 11) := by delF 11
private theorem b4 : valid true (ent 12) := by delF 12
private theorem b5 : valid true (ent 13) := by delF 13
private theorem b6 : valid true (ent 14) := by delF 14
private theorem b7 : valid true (ent 15) := by delF 15
attribute [local irreducible] upper ent
theorem upB (i : Fin 8) : valid true (ent (8+i.val)) := by fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
