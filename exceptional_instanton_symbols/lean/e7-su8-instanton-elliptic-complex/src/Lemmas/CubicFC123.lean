import Lemmas.CubicFC1
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full2 : LowRankCert.rank? 32 (fastBlock false 2) = some (expected false 2) := by decide +kernel
theorem full3 : LowRankCert.rank? 32 (fastBlock false 3) = some (expected false 3) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
