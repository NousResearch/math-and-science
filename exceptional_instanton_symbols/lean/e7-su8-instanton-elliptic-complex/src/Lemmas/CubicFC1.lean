import Lemmas.CubicFC0
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem full1 : LowRankCert.rank? 32 (fastBlock false 1) = some (expected false 1) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
