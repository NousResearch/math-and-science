import Lemmas.Quart1036Relations
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
lemma nullA : ∀ i : Fin 16, isNull i.val = true := by intro i; fin_cases i <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
