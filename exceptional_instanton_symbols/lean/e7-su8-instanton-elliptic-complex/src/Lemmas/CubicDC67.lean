import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem del6 : LowRankCert.rank? 32 (fastBlock true 6) = some (expected true 6) := by decide +kernel
theorem del7 : LowRankCert.rank? 32 (fastBlock true 7) = some (expected true 7) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
