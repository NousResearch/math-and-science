import Lemmas.QcD671InputB
import Lemmas.QcDelOne
namespace E7Su8InstantonComplex.QcPacked.D671
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option Elab.async false
theorem replay : (run ∅ batches).map (fun t => t.size) = some 671 := by decide +kernel
theorem rank : Module.finrank ℂ (qcBlock true R693.w) = 671 :=
  block.trans (payload_rank rs batches tags replay)
end E7Su8InstantonComplex.QcPacked.D671
namespace E7Su8InstantonComplex
theorem qc_total_deleted : qcOrbitTotal true = 141078 := by
  apply QcDelSum.conditional671
  change Module.finrank ℂ (qcBlock true (qcRep (qcDec 122222222))) = 671
  have hw : qcRep (qcDec 122222222) = QcPacked.R693.w := by decide +kernel
  exact (congrArg (fun w : QcWeight => Module.finrank ℂ (qcBlock true w)) hw).trans QcPacked.D671.rank
end E7Su8InstantonComplex
