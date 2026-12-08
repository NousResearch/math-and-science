import Lemmas.ForwardDrop
import Lemmas.Quartic
namespace E7Su8InstantonComplex
theorem split_bounds (z : Fin 70 → ℂ) (hz : z ≠ 0) : 69 ≤ cRank C2a z ∧ 2283 ≤ cRank C3a z ∧ 48117 ≤ cRank C4a z := by
  apply split_bounds_of_drop _ z hz
  have hf : Module.finrank ℂ C4a = qcOrbitTotal false := qc_rank_orbits false
  have hd : Module.finrank ℂ (C4a.map (erase 0)) = qcOrbitTotal true := qc_rank_orbits true
  rw [←hf,←hd,quartic_ranks.1,quartic_ranks.2]
end E7Su8InstantonComplex
