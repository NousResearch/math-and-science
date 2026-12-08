import Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private def w : QcWeight := ![2,2,2,4,1,1,2,2]
private def xs : List QcRaw := eval% qcList (qcPack w)
private lemma hxs : qcList (qcPack w) = xs := by decide +kernel
private lemma hv : qcSrcOK w xs = true := by decide +kernel
theorem ranks34_29 : Module.finrank ℂ (qcBlock false ![2,2,2,4,1,1,2,2]) = 34 ∧ Module.finrank ℂ (qcBlock true ![2,2,2,4,1,1,2,2]) = 29 := ⟨certify w xs hxs hv (by decide +kernel),certify w xs hxs hv (by decide +kernel)⟩
end E7Su8InstantonComplex.QcPacked
