import Lemmas.QuarticLoss
import Lemmas.Four
import Lemmas.Tail
import Lemmas.Quadratic
namespace E6Sp4InstantonComplex
theorem main_theorem :
  Module.finrank ℝ sp4Subspace = 36 ∧ Module.finrank ℝ Q2 = 825 ∧ Module.finrank ℝ W3 = 1470 ∧ Module.finrank ℝ Q3 = 10010 ∧
  (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
  (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 20 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨a,b,c,d⟩ := proved_dims
  have f := forward_of_quartic_loss (by rw [four_ranks.1,four_ranks.2])
  exact ⟨a,b,c,d,real_gap,2,Gram3,by decide,quadratic_gram,gram_tail f⟩
end E6Sp4InstantonComplex
