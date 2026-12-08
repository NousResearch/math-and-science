import Lemmas.QuartDel32Forward
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
theorem c0 : valid true (ent 16) := by delF 16
theorem c1 : valid true (ent 17) := by delF 17
theorem c2 : valid true (ent 18) := by delF 18
theorem c3 : valid true (ent 19) := by delF 19
attribute [local irreducible] upper ent
theorem firstC (i : Fin 4) : valid true (ent (16+i.val)) := by fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
