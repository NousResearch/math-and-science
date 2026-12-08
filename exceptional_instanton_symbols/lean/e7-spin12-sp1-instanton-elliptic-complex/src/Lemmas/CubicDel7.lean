import Lemmas.CubicDel3
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem del7 : RankCert.rank? 200 (fastBlock true false 7) = some 513 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
