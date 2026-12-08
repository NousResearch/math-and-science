import Mathlib
namespace F4InstantonComplex
theorem compact_constrained_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Set (E →L[ℝ] E)) (hP : IsClosed P) (x : E) : IsCompact ((fun g : E ≃ₗᵢ[ℝ] E => g x) '' {g | g.toLinearIsometry.toContinuousLinearMap ∈ P}) := by
  let S : Set (E →L[ℝ] E) := {T | ∀ y, ‖T y‖ = ‖y‖}
  have hS : IsClosed S := by
    dsimp [S]; rw [Set.ofPred_forall]; apply isClosed_iInter; intro y
    apply isClosed_eq _ continuous_const
    exact (continuous_id.clm_apply continuous_const).norm
  have hcomp : IsCompact (S ∩ P) := by
    apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset (hS.inter hP)
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact T.opNorm_le_bound (by norm_num) (fun y => by rw [hT.1 y, one_mul])
  have hv : Continuous (fun T : E →L[ℝ] E => T x) := continuous_id.clm_apply continuous_const
  convert hcomp.image hv using 1
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.toLinearIsometry.toContinuousLinearMap, ⟨g.norm_map, hg⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hP'⟩, rfl⟩
    let L : E →ₗᵢ[ℝ] E := ⟨T.toLinearMap, hT⟩
    let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective L ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective)
    exact ⟨g, hP', rfl⟩
end F4InstantonComplex
