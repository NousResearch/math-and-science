import Lemmas.Tuples
namespace E6Sp4InstantonComplex
theorem numeric_dims (a : Module.finrank ℝ sp4Subspace = 36) (b : Module.finrank ℝ W3 = 1470) : Module.finrank ℝ Q2 = 825 ∧ Module.finrank ℝ Q3 = 10010 := by
  have u := Submodule.finrank_add_finrank_orthogonal sp4Subspace
  have v := Submodule.finrank_add_finrank_orthogonal W3
  rw [a,form_dims] at u; rw [b,form_dims] at v
  change 36 + Module.finrank ℝ Q2 = _ at u
  change 1470 + Module.finrank ℝ Q3 = _ at v
  norm_num [Nat.choose] at u v
  exact ⟨by omega,by omega⟩
end E6Sp4InstantonComplex
