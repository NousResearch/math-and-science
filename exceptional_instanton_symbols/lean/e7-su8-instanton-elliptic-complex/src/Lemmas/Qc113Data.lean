import Lemmas.QcCert
import Lemmas.RankSnapshots
namespace E7Su8InstantonComplex.QcPacked.R113
open LowRankCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
def w : QcWeight := ![1,1,2,2,2,2,3,3]
def xs : List QcRaw := eval% qcList (qcPack w)
def mat : List Row := eval% xs.map (fast false)
lemma source_eq : qcList (qcPack w) = xs := by decide +kernel
lemma source_valid : qcSrcOK w xs = true := by decide +kernel
lemma matrix_eq : xs.map (fast false) = mat := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R113
