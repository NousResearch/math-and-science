import Lemmas.ChartFrameMixed
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
def chartMixedL : ChartMatrix →ₗ[ℂ] PencilC (Form 2) where
  toFun := chartMixed
  map_add' M N := by
    apply (chartAltModel 2).injective; ext v; simp only [map_add,add_apply,chartMixed_eval,LinearMap.add_apply]; ring
  map_smul' c M := by
    apply (chartAltModel 2).injective; ext v; simp only [map_smul,smul_apply,chartMixed_eval,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
/-- The project now needs only matrix span certificates, no exterior algebra or metric arguments. -/
theorem chartElementary_of_matrix (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k, let r := chartNormalized j hj; (LinearMap.toMatrix' (chartHalfChange r).toLinearMap).transpose * chartFrameMatrix k * LinearMap.toMatrix' (chartHalfChange r.symm).toLinearMap ∈ Submodule.span ℂ (Set.range chartFrameMatrix)) : HasElementaryPencilAction j := by
  have images : Submodule.span ℂ (Set.range chartFrameMatrix) ≤ (e6u1Subspace.baseChange ℂ).comap chartMixedL := by
    apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩
    have he : chartMixed (chartFrameMatrix k) ∈ e6u1Subspace.baseChange ℂ := by rw [←chartFrame_mixed]; exact Submodule.tmul_mem_baseChange_of_mem 1 (tfPrimal k).property
    exact he
  apply chartElementary_of_frame j hj; intro k
  rw [chartFrame_mixed,chartMixed_pull]; exact images (h k)
end
end E6InstantonComplex
