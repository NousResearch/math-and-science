import Lemmas.QuartNumAutoData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem medE (k : Fin 7) : (midband (24+k.val)).all (MP.test true) = true := by fin_cases k <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
