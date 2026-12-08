import Lemmas.Qc113First
namespace E7Su8InstantonComplex.QcPacked.R283
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
def w : QcWeight := ![1,2,2,2,2,2,2,3]
def xs : List QcRaw := eval% qcList (qcPack w)
def mat : List Row := eval% xs.map (fast false)
lemma source_eq : qcList (qcPack w) = xs := by decide +kernel
lemma source_valid : qcSrcOK w xs = true := by decide +kernel
lemma matrix_eq : xs.map (fast false) = mat := by decide +kernel
lemma start : (prefixState mat 0).map frozen = some .nil := first_snapshot mat
rank_chunk mat s20 h20 start 0 20
rank_chunk mat s40 h40 h20 20 20
rank_chunk mat s60 h60 h40 40 20
rank_chunk mat s80 h80 h60 60 20
rank_chunk mat s100 h100 h80 80 20
rank_chunk mat s120 h120 h100 100 20
end E7Su8InstantonComplex.QcPacked.R283
