import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full6 : LowRankCert.rank? 32 (fastBlock false 6) = some (expected false 6) := by decide +kernel
theorem full7 : LowRankCert.rank? 32 (fastBlock false 7) = some (expected false 7) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
