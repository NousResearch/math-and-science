import Lemmas.RealSplit
import Lemmas.WeightBlocks
import Lemmas.RanksThree
import Lemmas.RealQuadraticDimensions
namespace E8So16InstantonComplex
theorem real_dimensions_proved : RealDims := by
  obtain ⟨_,hw,_,_,_⟩ := real_split fermion_congruence
  have h3 := ranks_three
  simp only [← weight_blocks] at h3
  have hp := W3.finrank_add_finrank_orthogonal
  change Module.finrank ℝ W3 + Module.finrank ℝ Q3 = _ at hp
  rw [form_dimension] at hp
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial] at hp
  exact ⟨real_quadratic_dims.1,real_quadratic_dims.2,by omega,by omega⟩
end E8So16InstantonComplex
