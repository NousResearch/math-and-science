import Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private def w : QcWeight := ![1,1,1,1,3,3,3,3]
private def xs : List QcRaw := eval% qcList (qcPack w)
theorem deleted15 : Module.finrank ℂ (qcBlock true ![1,1,1,1,3,3,3,3]) = 15 := certify w xs (by decide +kernel) (by decide +kernel) (by decide +kernel)
end E7Su8InstantonComplex.QcPacked
