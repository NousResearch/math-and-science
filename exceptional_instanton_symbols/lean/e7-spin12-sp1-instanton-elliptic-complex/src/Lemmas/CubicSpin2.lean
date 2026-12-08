import Lemmas.CubicPick
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem spin2 : RankCert.rank? 200 (fastBlock false true 2) = some 528 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
