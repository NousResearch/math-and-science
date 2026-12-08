import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full4 : LowRankCert.rank? 32 (fastBlock false 4) = some (expected false 4) := by decide +kernel
theorem full5 : LowRankCert.rank? 32 (fastBlock false 5) = some (expected false 5) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
