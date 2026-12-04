import Lemmas.AlbertCore

theorem F4InstantonComplex.dual_exact (ξ : V) (h0 : LinearMap.ker (d0 ξ) = ⊥) (h1 : LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ)) (h2 : LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ)) : LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.orthogonal_range, ← LinearMap.orthogonal_ker, h2]
  · rw [← LinearMap.orthogonal_range, ← LinearMap.orthogonal_ker, h1]
  · rw [← LinearMap.orthogonal_ker, h0, Submodule.bot_orthogonal_eq_top]
