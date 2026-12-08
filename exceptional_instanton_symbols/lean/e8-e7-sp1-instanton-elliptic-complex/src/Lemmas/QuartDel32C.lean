import Lemmas.QuartDel32CF
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem c4 : valid true (ent 20) := by delF 20
private theorem c5 : valid true (ent 21) := by delF 21
private theorem c6 : valid true (ent 22) := by delF 22
private theorem c7 : valid true (ent 23) := by delF 23
attribute [local irreducible] upper ent
theorem upC (i : Fin 8) : valid true (ent (16+i.val)) := by fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
