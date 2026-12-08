import Lemmas.Qc113First
namespace E7Su8InstantonComplex.QcPacked.R113
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
rank_chunk mat s80 h80 h60 60 20
rank_chunk mat s96 h96 h80 80 16
rank_chunk mat s105 h105 h96 96 9
rank_chunk mat s110 h110 h105 105 5
rank_chunk mat s114 h114 h110 110 4
rank_chunk mat s117 h117 h114 114 3
rank_chunk mat s119 h119 h117 117 2
rank_chunk mat s120 h120 h119 119 1
rank_chunk mat s121 h121 h120 120 1
lemma rk : rank? 1024 mat = some 113 := finish h121 (by decide +kernel) (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.R113
namespace E7Su8InstantonComplex.QcPacked
theorem full113 : Module.finrank ℂ (qcBlock false ![1,1,2,2,2,2,3,3]) = 113 := certify R113.w R113.xs R113.source_eq R113.source_valid (R113.matrix_eq ▸ R113.rk)
end E7Su8InstantonComplex.QcPacked
