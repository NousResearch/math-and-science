import Mathlib
namespace F4InstantonComplex
theorem compact_orbit_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Set (E ≃ₗᵢ[ℝ] E)) (h ξ : E) (hne : G.Nonempty)
    (hcomp : ∀ a ∈ G, ∀ b ∈ G, a.trans b ∈ G)
    (hc : IsCompact ((fun a : E ≃ₗᵢ[ℝ] E => a h) '' G)) :
    ∃ g ∈ G, ∀ (γ : ℝ → E) (w : E), γ 0 = h →
      (∀ z, γ z ∈ (fun a : E ≃ₗᵢ[ℝ] E => a h) '' G) →
      HasDerivAt γ w 0 → inner ℝ w (g.symm ξ) = 0 := by
  obtain ⟨_, ⟨g, hg, rfl⟩, hm⟩ := hc.exists_isMaxOn (hne.image _) ((continuous_id.inner continuous_const : Continuous (fun x : E => inner ℝ x ξ)).continuousOn)
  refine ⟨g, hg, ?_⟩
  intro γ w h0 hγ hder
  have hloc : IsLocalMax (fun z => inner ℝ (γ z) (g.symm ξ)) 0 := by
    apply Filter.Eventually.of_forall
    intro z
    obtain ⟨a, ha, heq⟩ := hγ z
    change inner ℝ (γ z) (g.symm ξ) ≤ inner ℝ (γ 0) (g.symm ξ)
    change a h = γ z at heq
    rw [h0, ← heq, ← g.inner_map_map (a h) (g.symm ξ), ← g.inner_map_map h (g.symm ξ), g.apply_symm_apply]
    exact (isMaxOn_iff.mp hm) _ ⟨a.trans g, hcomp _ ha _ hg, rfl⟩
  apply hloc.hasDerivAt_eq_zero
  simpa using hder.inner ℝ (hasDerivAt_const (0 : ℝ) (g.symm ξ))
end F4InstantonComplex
