import Lemmas.ChartAltWedge
namespace E6InstantonComplex
open TensorProduct
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def chartQuotPr (P : Submodule ℝ E) : PencilC E →ₗ[ℂ] PencilC Pᗮ := (Pᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Pᗮ).baseChange ℂ
lemma chartQuotPr_surj (P : Submodule ℝ E) : Function.Surjective (chartQuotPr P) := LinearMap.baseChange_surjective ℂ fun w => ⟨w,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
lemma chartQuotPr_ker (P : Submodule ℝ E) : (chartQuotPr P).ker = P.baseChange ℂ := by
  let p := (Pᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Pᗮ)
  have he : Function.Exact P.subtype p := LinearMap.exact_iff.mpr (by simp [p,Submodule.ker_orthogonalProjectionOnto])
  apply LinearMap.exact_iff.mp
  exact Module.Flat.lTensor_exact ℂ he
/-- Descend an automorphism preserving the ideal, not necessarily its orthogonal complement. -/
theorem chartQuot_descend (P : Submodule ℝ E) (g : PencilC E ≃ₗ[ℂ] PencilC E) (h : (P.baseChange ℂ).map g.toLinearMap ≤ P.baseChange ℂ) : ∃ a : PencilC Pᗮ ≃ₗ[ℂ] PencilC Pᗮ, ∀ w, a (chartQuotPr P w) = chartQuotPr P (g w) := by
  let p := chartQuotPr P
  let e := p.quotKerEquivOfSurjective (chartQuotPr_surj P)
  have hk : p.ker.map g.toLinearMap = p.ker := by rw [chartQuotPr_ker]; exact Submodule.eq_of_le_of_finrank_le h (le_of_eq (g.finrank_map_eq _).symm)
  let a := Submodule.Quotient.equiv p.ker p.ker g hk
  refine ⟨e.symm.trans (a.trans e), fun w => ?_⟩
  change e (a (e.symm (p w))) = p (g w)
  rw [← p.quotKerEquivOfSurjective_apply_mk (chartQuotPr_surj P) w]
  change e (a (e.symm (e (Submodule.Quotient.mk w)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
end
end E6InstantonComplex
