import Lemmas.QuartDel32Forward
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem a2 : valid true (ent 2) := by delF 2
private theorem a3 : valid true (ent 3) := by delF 3
private theorem a4 : valid true (ent 4) := by delF 4
private theorem a5 : valid true (ent 5) := by delF 5
private theorem a6 : valid true (ent 6) := by delF 6
private theorem a7 : valid true (ent 7) := by delF 7
attribute [local irreducible] upper ent
theorem upA (i : Fin 8) : valid true (ent i.val) := by fin_cases i <;> first | exact upperRow0 | exact forwardOne | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
