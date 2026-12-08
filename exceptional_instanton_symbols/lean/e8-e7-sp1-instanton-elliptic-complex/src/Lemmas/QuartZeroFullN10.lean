import Lemmas.QuartZeroFullNullBase
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem n10 (j : Fin 16) : checkN (160+j.val) = true := by fin_cases j <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
