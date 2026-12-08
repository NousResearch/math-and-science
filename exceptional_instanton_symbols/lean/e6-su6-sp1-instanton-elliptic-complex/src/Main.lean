import Lemmas.Forward
import Lemmas.UniformGap
import Lemmas.Quadratic
import Lemmas.Tail
namespace E6Su6Sp1InstantonComplex
noncomputable section
theorem main_theorem :
    Module.finrank ℝ su6Subspace = 35 ∧ Module.finrank ℝ su6sp1Subspace = 38 ∧ Module.finrank ℝ Q2 = 742 ∧ Module.finrank ℝ W3_su6 = 1400 ∧ Module.finrank ℝ W3 = 1480 ∧ Module.finrank ℝ Q3 = 8400 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 20 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨a,b,c,d,e,f⟩ := numeric_dims
  exact ⟨a,b,c,d,e,f,uniform_gap,2,Gram3,by decide,quadratic_gram,gram_tail forward_exact⟩
end
end E6Su6Sp1InstantonComplex
