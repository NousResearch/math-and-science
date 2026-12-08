import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem del2 : LowRankCert.rank? 32 (fastBlock true 2) = some (expected true 2) := by decide +kernel
theorem del3 : LowRankCert.rank? 32 (fastBlock true 3) = some (expected true 3) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
