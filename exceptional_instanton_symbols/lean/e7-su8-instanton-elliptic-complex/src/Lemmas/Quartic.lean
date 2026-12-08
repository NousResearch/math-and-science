import Lemmas.QcFinal
import Lemmas.QcTotalFull
import Lemmas.QcTotalDeleted
namespace E7Su8InstantonComplex
theorem quartic_ranks : Module.finrank ℂ C4a = 145355 ∧ Module.finrank ℂ (C4a.map (erase 0)) = 141078 :=
  qc_ranks_from_totals qc_total_full qc_total_deleted
end E7Su8InstantonComplex
