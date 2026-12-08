import Lemmas.ExteriorDerivAction
namespace F4InstantonComplex

theorem exterior_naturality (g : V ≃ₗᵢ[ℝ] V) (hg : AlbertAction g) : ∃ e : (k : ℕ) → Form k ≃ₗᵢ[ℝ] Form k, (∀ k ξ (w : Form k), e (k+1) (wedge1 ξ w) = wedge1 (g ξ) (e k w)) ∧ (∀ w : Form 2, e 2 w ∈ f4Subspace ↔ w ∈ f4Subspace) :=
  ⟨formAct g, formAct_wedge g, formAct_f4 g hg⟩

end F4InstantonComplex
