import Lemmas.TorusData
import Lemmas.TorusRank
import Lemmas.TorusGrading
namespace E6Sp4InstantonComplex
theorem torus_specialize (y : CV) (hy : y 0 ≠ 0) : cRank C2a axis ≤ cRank C2a y ∧ cRank C3a axis ≤ cRank C3a y ∧ cRank C4a axis ≤ cRank C4a y := by
  obtain ⟨w, hw, hd⟩ := torus_weight_data
  obtain ⟨h₂,h₃,h₄⟩ := torus_graded_exterior w hd
  exact ⟨torus_graded_rank w hw _ h₂ y hy, torus_graded_rank w hw _ h₃ y hy, torus_graded_rank w hw _ h₄ y hy⟩
end E6Sp4InstantonComplex
