import Lemmas.CubicFull1
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem full5 : RankCert.rank? 200 (fastBlock false false 5) = some 544 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
