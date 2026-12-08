import Lemmas.QuartZeroFullTrie
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem cG (j : Fin 8) : b (1536+32*j.val) 32 = true := by fin_cases j <;> decide +kernel
theorem cH : b 1792 28 = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
