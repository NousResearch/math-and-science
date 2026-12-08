import Lemmas.QuartNumDeletedSingles
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem hi : ∀ k : Fin 8, (singles (8+k.val)).all (test true) = true := by intro k; fin_cases k <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
