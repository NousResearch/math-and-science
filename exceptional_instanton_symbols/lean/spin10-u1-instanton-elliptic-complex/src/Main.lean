import Lemmas.TupleDimensions
import Lemmas.WedgeSquare
import Lemmas.ProjectionChain
import Lemmas.HilbertTwo
import Lemmas.HilbertThree
import Lemmas.ComplementDimensions
import Lemmas.SplitHilbert
import Lemmas.DeletedHilbert
import Lemmas.CoordinateSymbols
import Lemmas.WeightDegeneration
import Lemmas.RealProjectionQuotient
import Lemmas.PrefixExact
import Lemmas.UniformGap
import Lemmas.PolynomialEntries
import Lemmas.DualExact
namespace Spin10InstantonComplex
noncomputable section
theorem main_theorem :
    Module.finrank ℝ spin10Subspace = 45 ∧ Module.finrank ℝ spin10u1Subspace = 46 ∧ Module.finrank ℝ Q2 = 450 ∧ W3_spin10 = W3 ∧ Module.finrank ℝ W3 = 1440 ∧ Module.finrank ℝ Q3 = 3520 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 30 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  obtain ⟨s,t⟩ := spin_two_ranks
  obtain ⟨a,b⟩ := spin_three_ranks
  have hd (k : ℕ) := tuple_dimensions k
  obtain ⟨u,v,w⟩ := complement_dimensions t a b ((hd 2).trans (by decide)) ((hd 3).trans (by decide))
  have he (x : V) (hx : x ≠ 0) : PrefixAt x := by
    apply prefix_squeeze x (projection_chain (fun x w => wedge_square x w) x) _ ((hd 0).trans (by decide)) ((hd 1).trans (by decide)) u w
    apply transfer_real _ x hx
    intro k z hz
    exact degenerate_rank k z hz (fun i => (axis_rank k i (split_hilbert k) (deleted_hilbert k i)).ge)
  refine ⟨s,t,u,v,b,w,uniform_gap (fun x hx => (he x hx).2.2.1),2,middle,by decide,polynomial_middle,fun x => (dual_exact x).1,?_⟩
  intro x hx
  have e := he x hx
  exact ⟨e.1,e.2.1,e.2.2.1,(dual_exact x).2 e⟩
end
end Spin10InstantonComplex
