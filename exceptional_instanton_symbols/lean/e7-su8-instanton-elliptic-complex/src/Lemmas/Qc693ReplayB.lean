import Lemmas.Qc693ReplayA
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
packed_batch 1 b1
packed_batch 2 b2
packed_batch 3 b3
packed_batch 4 b4
theorem four_len : b4.length = 100 := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
