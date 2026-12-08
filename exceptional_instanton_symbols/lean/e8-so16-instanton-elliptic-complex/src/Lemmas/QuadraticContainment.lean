import Lemmas.RealSplitTransport
import Lemmas.RealQuadraticDimensions
namespace E8So16InstantonComplex
open Module
noncomputable section
lemma split_two_eq_of_contains (e : CV ≃ₗ[ℂ] CV) (h : ∀ g : Fin 120, (fun t : IncTuple 2 => (so16Entry g (t.1 0) (t.1 1) : ℂ)) ∈ (splitIdeal 2).map (pullForms e 2).toLinearMap) : (splitIdeal 2).map (pullForms e 2).toLinearMap = Submodule.span ℂ (Set.range (fun g : Fin 120 => fun t : IncTuple 2 => (so16Entry g (t.1 0) (t.1 1) : ℂ))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩; exact h g
  · rw [← extSpace_so16,extSpace_finrank,real_quadratic_dims.1,LinearEquiv.finrank_map_eq]
    exact finrank_range_le_card (R:=ℂ) splitForm
lemma real_split_of_generator_mem (e : CV ≃ₗ[ℂ] CV) (h : ∀ g : Fin 120, (fun t : IncTuple 2 => (so16Entry g (t.1 0) (t.1 1) : ℂ)) ∈ (splitIdeal 2).map (pullForms e 2).toLinearMap) : SplitBridge := real_split_of_pull_two e (split_two_eq_of_contains e h)
end
end E8So16InstantonComplex
