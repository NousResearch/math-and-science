import Lemmas.QuartWeightSourceChecks
namespace E8E7Sp1InstantonComplex.QuartWeights
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma bb00 : inputBand 0 2 = true := by decide +kernel
lemma bb02 : inputBand 2 2 = true := by decide +kernel
lemma bb04 : inputBand 4 2 = true := by decide +kernel
lemma bb06 : inputBand 6 2 = true := by decide +kernel
lemma bb08 : inputBand 8 2 = true := by decide +kernel
lemma bb10 : inputBand 10 2 = true := by decide +kernel
lemma bb12 : inputBand 12 2 = true := by decide +kernel
lemma bb14 : inputBand 14 2 = true := by decide +kernel
theorem band0 : inputBand 0 16 = true := band_append 0 8 8 (band_append 0 4 4 (band_append 0 2 2 bb00 bb02) (band_append 4 2 2 bb04 bb06)) (band_append 8 4 4 (band_append 8 2 2 bb08 bb10) (band_append 12 2 2 bb12 bb14))
end E8E7Sp1InstantonComplex.QuartWeights
