import Lemmas.CubicBuckets
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem spin4 : RankCert.rank? 200 (block false true 4) = some 528 := by decide +kernel
end E7Spin12Sp1InstantonComplex.CubicCert
