import Mathlib.Analysis.Normed.Module.FiniteDimension
open Filter Topology
namespace E8So16InstantonComplex
/-- The rank at the pointwise limit is an eventual lower bound for the ranks. -/
theorem eventually_finrank_range_ge {𝕜 V W α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] {l : Filter α} (f : α → V →ₗ[𝕜] W) (g : V →ₗ[𝕜] W) (h : ∀ v, Tendsto (fun a => f a v) l (𝓝 (g v))) : ∀ᶠ a in l, Module.finrank 𝕜 (LinearMap.range g) ≤ Module.finrank 𝕜 (LinearMap.range (f a)) := by
  classical
  let B := Module.finBasis 𝕜 (LinearMap.range g)
  choose v hv using fun i => (B i).property
  have hli : LinearIndependent 𝕜 (fun i => g (v i)) := by
    rw [show (fun i => g (v i)) = g.range.subtype ∘ B from funext hv]
    exact B.linearIndependent.map' g.range.subtype (Submodule.ker_subtype _)
  have ht := tendsto_pi_nhds.mpr (fun i => h (v i))
  have he : ∀ᶠ a in l, LinearIndependent 𝕜 (fun i => f a (v i)) := ht (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  filter_upwards [he] with a ha
  have hi : LinearIndependent 𝕜 (fun i => (f a).rangeRestrict (v i)) := LinearIndependent.of_comp (f a).range.subtype ha
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
end E8So16InstantonComplex
