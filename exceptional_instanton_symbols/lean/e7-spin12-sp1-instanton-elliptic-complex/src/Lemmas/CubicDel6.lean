import Lemmas.CubicDel2
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem del6 : RankCert.rank? 200 (fastBlock true false 6) = some 542 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
