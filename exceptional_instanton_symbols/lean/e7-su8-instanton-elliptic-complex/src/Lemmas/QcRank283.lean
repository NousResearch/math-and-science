import Lemmas.Qc283To312
import Lemmas.Qc283Tail
namespace E7Su8InstantonComplex.QcPacked.R283
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
theorem h315 : (prefixState mat 315).map frozen = some s306 := tail315 h312
lemma rk : rank? 1024 mat = some 283 := finish h315 (by decide +kernel) (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.R283
namespace E7Su8InstantonComplex.QcPacked
theorem full283 : Module.finrank ℂ (qcBlock false ![1,2,2,2,2,2,2,3]) = 283 := certify R283.w R283.xs R283.source_eq R283.source_valid (R283.matrix_eq ▸ R283.rk)
end E7Su8InstantonComplex.QcPacked
