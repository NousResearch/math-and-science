import Lemmas.QuartZeroFullNullBase
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem n9 (j : Fin 16) : checkN (144+j.val) = true := by fin_cases j <;> decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
