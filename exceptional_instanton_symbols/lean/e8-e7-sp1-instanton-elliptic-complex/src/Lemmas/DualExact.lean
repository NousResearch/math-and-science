import Lemmas.Model
namespace E8E7Sp1InstantonComplex

theorem dual_exact (he : ForwardExact) : (∀ x, LinearMap.adjoint (gram3 x) = gram3 x) ∧ Doubled gram3 := by
  constructor
  · intro x
    simp only [gram3, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  · intro x hx
    obtain ⟨h0, h1, h2, h3⟩ := he x hx
    refine ⟨h0, h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gram3, LinearMap.ker_adjoint_comp_self, h3]
    · rw [gram3, LinearMap.range_adjoint_comp_self, ← LinearMap.orthogonal_ker, h3,
          LinearMap.orthogonal_range]
    · rw [← LinearMap.orthogonal_ker, h2, LinearMap.orthogonal_range]
    · rw [← LinearMap.orthogonal_ker, h1, LinearMap.orthogonal_range]
    · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]
end E8E7Sp1InstantonComplex
