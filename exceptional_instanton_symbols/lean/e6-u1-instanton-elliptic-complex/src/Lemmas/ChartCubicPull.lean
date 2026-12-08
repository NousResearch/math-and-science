import Lemmas.ChartAltWedge
namespace E6InstantonComplex
open Set TensorProduct
noncomputable section
private def unc (n : ℕ) : (ChartAxes →ₗ[ℂ] ChartAlt n) →ₗ[ℂ] ChartAlt (n+1) where
  toFun := AlternatingMap.alternatizeUncurryFin
  map_add' := AlternatingMap.alternatizeUncurryFin_add
  map_smul' := AlternatingMap.alternatizeUncurryFin_smul
def chartWedgeC (n : ℕ) : PencilC V →ₗ[ℂ] PencilC (Form n) →ₗ[ℂ] PencilC (Form (n+1)) := LinearMap.mk₂ ℂ (fun z w => (chartAltModel (n+1)).symm (unc n ((LinearMap.smulRightₗ (chartCotangent z)) (chartAltModel n w)))) (by intros; simp only [map_add,LinearMap.add_apply]) (by intros; simp only [map_smul,LinearMap.smul_apply]) (by intros; simp only [map_add]) (by intros; simp only [map_smul])
lemma chartWedgeC_real {n : ℕ} (x : V) (w : Form n) : chartWedgeC n (pencilReal x) (pencilReal w) = pencilReal (wedge1 x w) := by change (chartAltModel _).symm (chartAltWedge _ _) = _; rw [← chartAltWedge_real, LinearEquiv.symm_apply_apply]
lemma chartWedgeC_pull (g : ChartAxes ≃ₗ[ℂ] ChartAxes) (n : ℕ) (x : PencilC V) (w : PencilC (Form n)) : chartWedgeC n (chartOnePull g x) (chartExteriorPull g n w) = chartExteriorPull g (n+1) (chartWedgeC n x w) := by
  apply (chartAltModel _).injective
  simp only [chartExteriorPull,chartOnePull,LinearEquiv.trans_apply,chartWedgeC,LinearMap.mk₂_apply,LinearEquiv.apply_symm_apply]
  ext v
  change (chartAltWedge (g.dualMap (chartCotangent x)) ((chartAltModel n w).compLinearMap g.toLinearMap)) v = (chartAltWedge (chartCotangent x) (chartAltModel n w)) (fun i => g (v i))
  simp only [chartAltWedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply, smul_apply, AlternatingMap.compLinearMap_apply]
  rfl
lemma chart_tmul_as_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℂ) (w : E) : a ⊗ₜ[ℝ] w = a • pencilReal w := by simp [pencilReal,TensorProduct.smul_tmul']
lemma chartWedge_mem_ideal (x : PencilC V) (w : PencilC (Form 2)) (hw : w ∈ e6u1Subspace.baseChange ℂ) : chartWedgeC 2 x w ∈ W3.baseChange ℂ := by
  rcases hw with ⟨v,rfl⟩
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simpa using (W3.baseChange ℂ).add_mem ha hb
  | tmul a x =>
    rw [chart_tmul_as_smul,map_smul,LinearMap.smul_apply]; apply Submodule.smul_mem
    induction v using TensorProduct.inductionOn with
    | add z u hz hu => simpa using (W3.baseChange ℂ).add_mem hz hu
    | tmul b v =>
      rw [LinearMap.baseChange_tmul,chart_tmul_as_smul,map_smul,chartWedgeC_real]
      apply Submodule.smul_mem
      exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span ⟨x,_,v.property,rfl⟩ : wedge1 x (v:Form 2) ∈ W3)
set_option maxRecDepth 8000 in
lemma chartExteriorPull_cubic (g : ChartAxes ≃ₗ[ℂ] ChartAxes) (h : ∀ w ∈ e6u1Subspace.baseChange ℂ, chartExteriorPull g 2 w ∈ e6u1Subspace.baseChange ℂ) : (W3.baseChange ℂ).map (chartExteriorPull g 3).toLinearMap ≤ W3.baseChange ℂ := by
  apply Submodule.map_le_iff_le_comap.mpr
  conv_lhs => unfold W3; rw [Submodule.baseChange_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,w,hw,rfl⟩,rfl⟩
  have he := chartWedge_mem_ideal (chartOnePull g (pencilReal x)) _ (h (pencilReal w) (Submodule.tmul_mem_baseChange_of_mem 1 hw))
  rw [chartWedgeC_pull,chartWedgeC_real] at he
  exact he
end
end E6InstantonComplex
