import Lemmas.Qc693Source
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem source_valid : qcSrcOK w xs = true := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
