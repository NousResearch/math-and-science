import Lemmas.QuartNumAutoData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem medD (k : Fin 6) : (midband (18+k.val)).all (MP.test true) = true := by fin_cases k <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
