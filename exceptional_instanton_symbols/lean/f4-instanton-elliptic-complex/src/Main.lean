import Lemmas.JordanPolarization
import Lemmas.TraceCoordinates
import Lemmas.TraceSkew
import Lemmas.GradedDimensions
import Lemmas.ComplementDimensions
import Lemmas.AllFibers
import Lemmas.ForwardExactness
import Lemmas.RayleighBounds
import Lemmas.MiddlePolynomial
import Lemmas.DualExactness
namespace F4InstantonComplex
noncomputable section
theorem main_theorem :
 (∀ X Y : Albert, jmul X Y = jmul Y X ∧ jmul (jmul (jmul X X) Y) X = jmul (jmul X X) (jmul Y X)) ∧
 (∀ v w : V, @inner ℝ V _ v w = (1/2 : ℝ)*jtrace (jmul (toAlbert v) (toAlbert w))) ∧
 (∀ A B u v : V, jtrace (jmul (jderiv (toAlbert A) (toAlbert B) (toAlbert u)) (toAlbert v)) + jtrace (jmul (toAlbert u) (jderiv (toAlbert A) (toAlbert B) (toAlbert v))) = 0) ∧
 Module.finrank ℝ f4Subspace = 52 ∧ Module.finrank ℝ Q2 = 273 ∧ Module.finrank ℝ W3 = 1326 ∧ Module.finrank ℝ Q3 = 1274 ∧
 (∀ ξ : V, (L2 ξ).comp (evalTrialityPoly (‖ξ‖^2) (jdet (toAlbert ξ)) (L2 ξ)) = 0) ∧
 (∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → (3/8 : ℝ)*‖ξ‖^2*‖ω‖^2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
 (∀ (ξ : V) (ω : Q2), @inner ℝ Q2 _ (L2 ξ ω) ω ≤ (7/8 : ℝ)*‖ξ‖^2*‖ω‖^2) ∧
 (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤) := by
  obtain ⟨hf,hw⟩ := ideal_dimensions
  obtain ⟨hq,hr⟩ := complement_dimensions hf hw
  have fw := fun (ξ : V) (h : ξ ≠ 0) => forward_exact ξ h (all_fibers ξ) hq
  have sp := fun (ξ : V) => spectral_consequences ξ (all_fibers ξ) (fun h => (fw ξ h).2.2)
  refine ⟨fun X Y => ⟨product_comm X Y, jordan_identity X Y⟩, trace_coordinates, trace_skew, hf, hq, hw, hr, fun ξ => (sp ξ).1, fun ξ => (sp ξ).2.1, fun ξ => (sp ξ).2.2, ?_⟩
  intro ξ h
  obtain ⟨h0,h1,h2⟩ := fw ξ h
  obtain ⟨h3,h4⟩ := middle_exact ξ (((all_fibers ξ).1 h).2.2) (sp ξ).1
  exact ⟨h0,h1,h2,h3,h4,dual_exact ξ h0 h1 h2⟩
end
end F4InstantonComplex
