import Lemmas.Frozen

namespace E6InstantonComplex
theorem dualExact (ξ : V) (D : Module.End ℝ Q3) (hs : D.adjoint = D) (h0 : (d0 ξ).ker = ⊥) (h1 : (d1 ξ).ker = (d0 ξ).range) (h2 : (d2 ξ).ker = (d1 ξ).range) (h3 : D.ker = (d2 ξ).range) : (d2 ξ).adjoint.ker = D.range ∧ (d1 ξ).adjoint.ker = (d2 ξ).adjoint.range ∧ (d0 ξ).adjoint.ker = (d1 ξ).adjoint.range ∧ (d0 ξ).adjoint.range = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.orthogonal_range, ← h3, LinearMap.orthogonal_ker, hs]
  · rw [← LinearMap.orthogonal_range, ← LinearMap.orthogonal_ker, h2]
  · rw [← LinearMap.orthogonal_range, ← LinearMap.orthogonal_ker, h1]
  · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]
end E6InstantonComplex
