import Lemmas.Qc113First
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def w : QcWeight := ![2,2,2,2,2,2,2,2]
def xs : List QcRaw := eval% qcList (qcPack w)
lemma source_eq : qcList (qcPack w) = xs := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
