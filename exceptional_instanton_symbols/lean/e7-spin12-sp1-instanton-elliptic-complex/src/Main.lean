import Lemmas.Forward
import Lemmas.Compact
import Lemmas.Quadratic
import Lemmas.Tail
namespace E7Spin12Sp1InstantonComplex
noncomputable section
theorem main_theorem :
  Module.finrank ℝ spin12Subspace = 66 ∧ Module.finrank ℝ spin12sp1Subspace = 69 ∧ Module.finrank ℝ Q2 = 1947 ∧ Module.finrank ℝ W3_spin12 = 4224 ∧ Module.finrank ℝ W3 = 4352 ∧ Module.finrank ℝ Q3 = 37312 ∧
  (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
  (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 20 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨a,b,c,d,e,f⟩ := numeric_dims
  exact ⟨a,b,c,d,e,f,compact_gap (fun x hx => (forward_exact x hx).2.2.1),2,Gram3,by decide,quadratic_gram,gram_tail forward_exact⟩
end
end E7Spin12Sp1InstantonComplex
