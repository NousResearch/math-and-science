import Lemmas.Qc283To306
namespace E7Su8InstantonComplex.QcPacked.R283
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
theorem h309 : (prefixState mat 309).map frozen = some s306 := advance (k:=3) h306 (by decide +kernel)
theorem h311 : (prefixState mat 311).map frozen = some s306 := advance (k:=2) h309 (by decide +kernel)
theorem h312 : (prefixState mat 312).map frozen = some s306 := advance (k:=1) h311 (by decide +kernel)
end E7Su8InstantonComplex.QcPacked.R283
