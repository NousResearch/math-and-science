import Mathlib
namespace E6InstantonComplex
/-- A nonzero diagonal pivot minor certifies the rank when its normalized rows reconstruct every generator. -/
theorem rankOfPivotReconstruction {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype I] [DecidableEq I] (v : J → E) (basisCol : I → J) (pivot : I → E →ₗ[K] K) (c : I → K) (hc : ∀ i, c i ≠ 0) (hm : ∀ i j, pivot i (v (basisCol j)) = if i=j then c i else 0) (hr : ∀ j, v j = ∑ i, (pivot i (v j) / c i) • v (basisCol i)) : Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card I := by
  classical
  have hspan : Submodule.span K (Set.range v) = Submodule.span K (Set.range (v ∘ basisCol)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [hr j]
      apply Submodule.sum_mem; intro i _; apply Submodule.smul_mem; exact Submodule.subset_span ⟨i,rfl⟩
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  rw [hspan]
  apply finrank_span_eq_card
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have he := congrArg (pivot i) h
  simp [map_sum,map_smul,hm,mul_ite] at he
  exact he.resolve_right (hc i)
end E6InstantonComplex
