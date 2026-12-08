import Lemmas.Qc693ReplayA
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
packed_batch 5 b5
packed_batch 6 b6
packed_batch 7 b7
packed_batch 8 b8
theorem eight_len : b8.length = 5 := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
