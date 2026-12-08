import Lemmas.AlbertRanks
import Lemmas.ReducedCubicInjective
import Lemmas.FullCubicNullity
namespace E6InstantonComplex
theorem wedgeRanks : Module.finrank ℝ W3_e6 = 4212 ∧ Module.finrank ℝ W3 = 4212 := by
  obtain ⟨hr,hg⟩ := albertRanks
  have a := cubicNullityFormula e6Subspace
  have b := cubicNullityFormula e6u1Subspace
  rw [hr,reducedCubicInjective,finrank_bot] at a
  rw [hg,fullCubicNullity] at b
  change Module.finrank ℝ (cubicIdeal e6Subspace) = 4212 ∧ Module.finrank ℝ (cubicIdeal e6u1Subspace) = 4212
  omega
end E6InstantonComplex
