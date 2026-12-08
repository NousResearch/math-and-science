import Lemmas.RealBounds
import Lemmas.ForwardExact
import Lemmas.ProjectedComplex
import Lemmas.WedgeSquare
import Lemmas.SymbolLinear
import Lemmas.Gap
import Lemmas.Gram
import Lemmas.DualExact
namespace E8E7Sp1InstantonComplex
noncomputable section
theorem main_theorem :
    Module.finrank ℝ e7Subspace = 133 ∧ Module.finrank ℝ e7sp1Subspace = 136 ∧ Module.finrank ℝ Q2 = 6080 ∧ Module.finrank ℝ W3_e7 = 14896 ∧ Module.finrank ℝ W3 = 15120 ∧ Module.finrank ℝ Q3 = 212800 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 20 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨hd,hb⟩ := real_bounds_dims
  have he := forward_exact hd hb (projected_complex wedge_square) form_dimension
  obtain ⟨hs,hdbl⟩ := dual_exact he
  exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2,uniform_gap symbol_linear he,2,gram3,by decide,gram_polynomial symbol_linear,hs,hdbl⟩
end
end E8E7Sp1InstantonComplex
