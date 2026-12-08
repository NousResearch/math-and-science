import Lemmas.CoordDims
import Lemmas.SplitDimensions
import Lemmas.SplitTwo
import Lemmas.Cubic
namespace E7Su8InstantonComplex
theorem numeric_dims : Module.finrank ℝ su8Subspace = 63 ∧ Module.finrank ℝ Q2 = 2352 ∧ Module.finrank ℝ W3 = 4340 ∧ Module.finrank ℝ Q3 = 50400 := by
  have a := split_dimensions.1.trans split_two.1
  have b := split_dimensions.2.trans cubic_ranks.1
  have u := Submodule.finrank_add_finrank_orthogonal su8Subspace
  have v := Submodule.finrank_add_finrank_orthogonal W3
  rw [a,form_dimensions] at u; rw [b,form_dimensions] at v
  change 63 + Module.finrank ℝ Q2 = _ at u
  change 4340 + Module.finrank ℝ Q3 = _ at v
  norm_num [Nat.choose] at u v
  exact ⟨a,by omega,b,by omega⟩
end E7Su8InstantonComplex
