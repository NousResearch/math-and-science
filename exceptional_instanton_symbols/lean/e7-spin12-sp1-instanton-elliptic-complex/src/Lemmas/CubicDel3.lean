import Lemmas.CubicPick
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem del3 : RankCert.rank? 200 (fastBlock true false 3) = some 528 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
