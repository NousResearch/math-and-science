import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem del0 : LowRankCert.rank? 32 (fastBlock true 0) = some (expected true 0) := by decide +kernel
theorem del1 : LowRankCert.rank? 32 (fastBlock true 1) = some (expected true 1) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
