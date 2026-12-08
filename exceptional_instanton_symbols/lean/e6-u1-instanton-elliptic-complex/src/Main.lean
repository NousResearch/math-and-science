import Lemmas.FormDimension
import Lemmas.WedgeRanks
import Lemmas.DimensionTransfer
import Lemmas.ExteriorChain
import Lemmas.FirstMap
import Lemmas.TraceGram
import Lemmas.WedgeGram
import Lemmas.ExactOfGap
import Lemmas.ChartSyzygies
import Lemmas.PolySquare
import Lemmas.SquareKernel
import Lemmas.DualExact
namespace E6InstantonComplex
noncomputable section
theorem main_theorem :
    Module.finrank ℝ e6Subspace = 78 ∧ Module.finrank ℝ e6u1Subspace = 79 ∧ Module.finrank ℝ Q2 = 1352 ∧ W3_e6 = W3 ∧ Module.finrank ℝ W3 = 4212 ∧ Module.finrank ℝ Q3 = 20592 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3), deg ≤ 40 ∧ IsHomogeneousPolySymbol deg D3 ∧ (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧ (∀ ξ : V, ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥ ∧ LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧ LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧ LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧ LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧ LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧ LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  classical
  obtain ⟨hr, hg⟩ := albertRanks
  obtain ⟨hw', hw⟩ := wedgeRanks
  obtain ⟨hq, habs, hq'⟩ := dimensionTransfer hg hw' hw formFinrank
  refine ⟨hr, hg, hq, habs, hw, hq', ⟨17/45, by norm_num, ?_⟩, ?_⟩
  · intro ξ ω hω
    simpa [L2, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq] using gramGapTwo ξ ω hω
  choose P hP using chartSyzygies
  let P' (a : Fin 27 × Fin 2) := P a.1 a.2
  let D (ξ : V) := ∑ a, (P' a ξ).adjoint.comp (P' a ξ)
  have hs (ξ : V) := squareKernel (fun a => P' a ξ)
  refine ⟨14, D, by decide, polySquare P' (fun a => (hP a.1).1 a.2), fun ξ => (hs ξ).1, ?_⟩
  intro ξ hx
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hx
  have h1 := exactOfGap _ _ (chainLeft ξ).1 (c := (20/27 : ℝ) * ‖ξ‖^2) (by positivity) (gramGapOne ξ)
  have h2 := exactOfGap _ _ (chainLeft ξ).2 (c := (17/45 : ℝ) * ‖ξ‖^2) (by positivity) (gramGapTwo ξ)
  have hD : (D ξ).ker = (d2 ξ).range := by
    rw [show (D ξ).ker = _ from (hs ξ).2]
    apply le_antisymm
    · obtain ⟨k, hk⟩ := atlasCover ξ hx
      exact le_trans (le_iInf (fun a : Fin 2 => iInf_le _ (k,a))) ((hP k).2.2 ξ hk)
    · exact le_iInf (fun a => (hP a.1).2.1 ξ a.2)
  exact ⟨injectiveFirst ξ hx,h1,h2,hD,dualExact ξ (D ξ) (hs ξ).1 (injectiveFirst ξ hx) h1 h2 hD⟩
end
end E6InstantonComplex
