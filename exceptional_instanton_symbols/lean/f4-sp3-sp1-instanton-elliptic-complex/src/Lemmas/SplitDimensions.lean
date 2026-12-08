import Lemmas.PullSpaces
namespace F4Sp3Sp1InstantonComplex
theorem split_dimensions : Module.finrank ℝ sp3Subspace = Module.finrank ℂ C2s ∧ Module.finrank ℝ sp3sp1Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3_sp3 = Module.finrank ℂ (csucc (k:=2) C2s) ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a := by
  have h (S : Submodule ℂ (CF 2)) : Module.finrank ℂ (csucc S) = Module.finrank ℂ (csucc (S.map pull2)) := by
    rw [←cpull_succ]; exact (Submodule.equivMapOfInjective (cpull splitE 3).toLinearMap (cpull splitE 3).injective (csucc S)).finrank_eq
  refine ⟨real_two_dims.1.trans split_two_ranks.1.symm,real_two_dims.2.1.trans split_two_ranks.2.symm,?_,?_⟩
  · rw [coordComplexify_finrank W3_sp3,coordComplexify_W3sp3,←pull_spaces.1]; exact h literalC2s
  · rw [coordComplexify_finrank W3,coordComplexify_W3,C3a,←pull_spaces.2]; exact h literalC2
end F4Sp3Sp1InstantonComplex
