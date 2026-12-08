import Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private def w1 : QcWeight := ![0,2,2,2,2,2,2,4]
private def x1 : List QcRaw := eval% qcList (qcPack w1)
private def w2 : QcWeight := ![0,1,2,2,2,3,3,3]
private def x2 : List QcRaw := eval% qcList (qcPack w2)
private def w3 : QcWeight := ![1,1,1,2,2,2,3,4]
private def x3 : List QcRaw := eval% qcList (qcPack w3)
private lemma h1 : qcList (qcPack w1) = x1 := by decide +kernel
private lemma v1 : qcSrcOK w1 x1 = true := by decide +kernel
private lemma h2 : qcList (qcPack w2) = x2 := by decide +kernel
private lemma v2 : qcSrcOK w2 x2 = true := by decide +kernel
private lemma h3 : qcList (qcPack w3) = x3 := by decide +kernel
private lemma v3 : qcSrcOK w3 x3 = true := by decide +kernel
theorem ranks10_12 (d : Bool) : Module.finrank ℂ (qcBlock d ![0,2,2,2,2,2,2,4]) = 10 ∧ Module.finrank ℂ (qcBlock d ![0,1,2,2,2,3,3,3]) = 12 ∧ Module.finrank ℂ (qcBlock d ![1,1,1,2,2,2,3,4]) = 12 := by
  cases d <;> exact ⟨certify w1 x1 h1 v1 (by decide +kernel),certify w2 x2 h2 v2 (by decide +kernel),certify w3 x3 h3 v3 (by decide +kernel)⟩
end E7Su8InstantonComplex.QcPacked
