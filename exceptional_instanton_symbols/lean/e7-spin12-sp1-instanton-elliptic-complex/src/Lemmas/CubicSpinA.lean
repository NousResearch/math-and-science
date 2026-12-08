import Lemmas.CubicPick
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem spin0 : RankCert.rank? 200 (fastBlock false true 0) = some 528 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
