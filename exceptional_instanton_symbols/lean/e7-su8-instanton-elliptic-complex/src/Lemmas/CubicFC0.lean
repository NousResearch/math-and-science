import Lemmas.CubicPick
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option trace.profiler true in
set_option trace.profiler.threshold 200 in
theorem full0 : LowRankCert.rank? 32 (fastBlock false 0) = some (expected false 0) := by decide +kernel
end E7Su8InstantonComplex.CubicCert
