import Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false
private def w : QcWeight := ![1,1,1,2,2,3,3,3]
private def xs : List QcRaw := eval% qcList (qcPack w)
private lemma hxs : qcList (qcPack w) = xs := by decide +kernel
private lemma hv : qcSrcOK w xs = true := by decide +kernel
theorem ranks44 (d : Bool) : Module.finrank ℂ (qcBlock d ![1,1,1,2,2,3,3,3]) = 44 := by
  cases d <;> exact certify w xs hxs hv (by decide +kernel)
end E7Su8InstantonComplex.QcPacked
