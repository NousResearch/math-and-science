import Lemmas.ChartCubicPull
import Lemmas.ChartQuotDescent
namespace E6InstantonComplex
open TensorProduct
noncomputable section
private theorem pr_wedge_real (x : V) (w : Form 2) : d2 x (Q2.orthogonalProjectionOnto w) = Q3.orthogonalProjectionOnto (wedge1 x w) := by
  have hw : w - Q2.starProjection w ∈ e6u1Subspace := by simpa only [Q2,Submodule.orthogonal_orthogonal] using (Submodule.sub_starProjection_mem_orthogonal (K := Q2) w)
  have he : wedge1 x (w - Q2.starProjection w) ∈ W3 := Submodule.subset_span ⟨x, _,hw,rfl⟩
  have hz : Q3.orthogonalProjectionOnto (wedge1 x (w - Q2.starProjection w)) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (W3.le_orthogonal_orthogonal he)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  exact hz.symm
@[simp] lemma chartQuotPr_real {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P : Submodule ℝ E) (w : E) : chartQuotPr P (pencilReal w) = pencilReal (Pᗮ.orthogonalProjectionOnto w) := LinearMap.baseChange_tmul _ _ _
def chartPr₂ : PencilC (Form 2) →ₗ[ℂ] PencilC Q2 := chartQuotPr e6u1Subspace
def chartPr₃ : PencilC (Form 3) →ₗ[ℂ] PencilC Q3 := chartQuotPr W3
/-- The frozen complex pencil is exactly wedge followed by the quotient, on arbitrary representatives. -/
theorem pencilD_chartQuotPr (z : PencilC V) (w : PencilC (Form 2)) : pencilD z (chartPr₂ w) = chartPr₃ (chartWedgeC 2 z w) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a x =>
    rw [chart_tmul_as_smul]; simp only [map_smul,LinearMap.smul_apply]; apply congrArg (a • ·)
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul b w =>
      rw [chart_tmul_as_smul]; simp only [map_smul]; apply congrArg (b • ·)
      rw [chartWedgeC_real,pencilD_real]
      change (d2 x).baseChange ℂ ((1:ℂ) ⊗ₜ[ℝ] (Q2.orthogonalProjectionOnto w)) = (1:ℂ) ⊗ₜ[ℝ] (Q3.orthogonalProjectionOnto (wedge1 x w))
      rw [LinearMap.baseChange_tmul,pr_wedge_real]
/-- The cubic action and intertwiner require only forward invariance of the quadratic ideal. -/
theorem chartActionOfQuadraticIdeal (g : ChartAxes ≃ₗ[ℂ] ChartAxes) (h : ∀ w ∈ e6u1Subspace.baseChange ℂ, chartExteriorPull g 2 w ∈ e6u1Subspace.baseChange ℂ) : ∃ a : PencilAction, a.oneForm = chartOnePull g := by
  obtain ⟨b,hb⟩ := chartQuot_descend e6u1Subspace (chartExteriorPull g 2) (Submodule.map_le_iff_le_comap.mpr h)
  obtain ⟨c,hc⟩ := chartQuot_descend W3 (chartExteriorPull g 3) (chartExteriorPull_cubic g h)
  let b' : PencilC Q2 ≃ₗ[ℂ] PencilC Q2 := b
  let c' : PencilC Q3 ≃ₗ[ℂ] PencilC Q3 := c
  have hb' (v) : b' (chartPr₂ v) = chartPr₂ (chartExteriorPull g 2 v) := hb v
  have hc' (v) : c' (chartPr₃ v) = chartPr₃ (chartExteriorPull g 3 v) := hc v
  refine ⟨⟨chartOnePull g,b',c',?_⟩,rfl⟩
  intro z w
  have hs : Function.Surjective chartPr₂ := chartQuotPr_surj _
  obtain ⟨v,rfl⟩ := hs w
  rw [hb',pencilD_chartQuotPr,pencilD_chartQuotPr,hc',chartWedgeC_pull]
end
end E6InstantonComplex
