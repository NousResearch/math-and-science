import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
def cubicSynthesis (G : Submodule ℝ (Form 2)) : (Fin 54 → G) →ₗ[ℝ] Form 3 := ∑ i : Fin 54, ((wedge1 (eVec i)).comp G.subtype).comp (LinearMap.proj i)
def cubicIdeal (G : Submodule ℝ (Form 2)) : Submodule ℝ (Form 3) := Submodule.span ℝ {y : Form 3 | ∃ (x : V) (w : Form 2), w ∈ G ∧ y = wedge1 x w}
theorem cubicSynthesis_range (G : Submodule ℝ (Form 2)) : (cubicSynthesis G).range = cubicIdeal G := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    unfold cubicSynthesis; rw [LinearMap.sum_apply]
    exact (cubicIdeal G).sum_mem fun i _ => Submodule.subset_span ⟨eVec i,(v i : Form 2),(v i).property,rfl⟩
  · apply Submodule.span_le.mpr
    rintro a ⟨x,w,hw,rfl⟩
    refine ⟨fun i => x i • (⟨w,hw⟩ : G), ?_⟩
    unfold cubicSynthesis; rw [LinearMap.sum_apply]
    ext t
    simp [wedge1, eVec, Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_assoc]
theorem cubicNullityFormula (G : Submodule ℝ (Form 2)) : Module.finrank ℝ (cubicIdeal G) + Module.finrank ℝ (cubicSynthesis G).ker = 54 * Module.finrank ℝ G := by
  rw [← cubicSynthesis_range]
  simpa [Module.finrank_pi_fintype] using (cubicSynthesis G).finrank_range_add_finrank_ker
end
end E6InstantonComplex
