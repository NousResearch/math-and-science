import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem del4 : LowRankCert.rank? 32 (fastBlock true 4) = some (expected true 4) := by decide +kernel
theorem del5 : LowRankCert.rank? 32 (fastBlock true 5) = some (expected true 5) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
