import Lemmas.Qc283To306
namespace E7Su8InstantonComplex.QcPacked.R283
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
private def step (n : ℕ) := (build 1024 (load s306 (certified_chunk h306)) ((mat.drop n).take 1)).map frozen = some s306
private theorem at312 : step 312 := by unfold step; decide +kernel
private theorem at313 : step 313 := by unfold step; decide +kernel
private theorem at314 : step 314 := by unfold step; decide +kernel
theorem tail315 (h : (prefixState mat 312).map frozen = some s306) : (prefixState mat 315).map frozen = some s306 := advance (k:=1) (advance (k:=1) (advance (k:=1) h at312) at313) at314
end E7Su8InstantonComplex.QcPacked.R283
