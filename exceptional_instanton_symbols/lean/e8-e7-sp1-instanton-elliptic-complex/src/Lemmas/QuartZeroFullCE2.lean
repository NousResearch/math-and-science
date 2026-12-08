import Lemmas.QuartZeroFullTrie
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem cEb (j : Fin 4) : b (1152+32*j.val) 32 = true := by fin_cases j <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
