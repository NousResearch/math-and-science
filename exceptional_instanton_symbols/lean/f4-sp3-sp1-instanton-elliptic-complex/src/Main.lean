import Lemmas.Forward
import Lemmas.Gap
import Lemmas.Quadratic
import Lemmas.Tail
namespace F4Sp3Sp1InstantonComplex
noncomputable section
theorem main_theorem :
    Module.finrank ℝ sp3Subspace = 21 ∧ Module.finrank ℝ sp3sp1Subspace = 24 ∧ Module.finrank ℝ Q2 = 354 ∧ Module.finrank ℝ W3_sp3 = 588 ∧ Module.finrank ℝ W3 = 644 ∧ Module.finrank ℝ Q3 = 2632 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 20 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨a,b,c,d,e,f⟩ := numeric_dims
  exact ⟨a,b,c,d,e,f,compact_gap forward_exact,2,Gram3,by decide,quadratic_gram,gram_tail forward_exact⟩
end
end F4Sp3Sp1InstantonComplex
