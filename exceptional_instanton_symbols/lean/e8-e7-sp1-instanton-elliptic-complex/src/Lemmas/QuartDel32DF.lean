import Lemmas.QuartDel32Forward
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
theorem d0 : valid true (ent 24) := by delF 24
theorem d1 : valid true (ent 25) := by delF 25
theorem d2 : valid true (ent 26) := by delF 26
theorem d3 : valid true (ent 27) := by delF 27
attribute [local irreducible] upper ent
theorem firstD (i : Fin 4) : valid true (ent (24+i.val)) := by fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
