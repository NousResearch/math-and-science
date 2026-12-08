import Lemmas.QcDeletedKey
namespace E7Su8InstantonComplex
theorem qc_ranks_from_totals (hf : qcOrbitTotal false = 145355) (hd : qcOrbitTotal true = 141078) : Module.finrank ℂ C4a = 145355 ∧ Module.finrank ℂ (C4a.map (erase 0)) = 141078 := ⟨(qc_rank_orbits false).trans hf,(qc_rank_orbits true).trans hd⟩
end E7Su8InstantonComplex
