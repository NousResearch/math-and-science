import Lemmas.CubicPick
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem full1 : RankCert.rank? 200 (fastBlock false false 1) = some 544 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
