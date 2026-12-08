import Lemmas.ChartFrameAction
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
abbrev ChartMatrix := Matrix (Fin 27) (Fin 27) ℂ
private def oneSlot : Module.Dual ℂ ChartAxes →ₗ[ℂ] ChartAlt 1 where
  toFun := AlternatingMap.ofSubsingleton ℂ ChartAxes ℂ (0 : Fin 1)
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl
private def antisym (B : LinearMap.BilinForm ℂ ChartAxes) : ChartAlt 2 := AlternatingMap.alternatizeUncurryFin (oneSlot.comp B)
private lemma antisym_eval (B : LinearMap.BilinForm ℂ ChartAxes) (v : Fin 2 → ChartAxes) : antisym B v = B (v 0) (v 1) - B (v 1) (v 0) := by
  rw [antisym,AlternatingMap.alternatizeUncurryFin_apply]; rw [Fin.sum_univ_two]; change (-1:ℤ)^0 • B (v 0) (v 1) + (-1:ℤ)^1 • B (v 1) (v 0) = _; simp [sub_eq_add_neg]
def chartPlus : ChartAxes →ₗ[ℂ] ChartHalf := (LinearMap.fst ℂ _ _).comp chartSplitAxes.symm.toLinearMap
def chartMinus : ChartAxes →ₗ[ℂ] ChartHalf := (LinearMap.snd ℂ _ _).comp chartSplitAxes.symm.toLinearMap
def chartMixed (M : ChartMatrix) : PencilC (Form 2) := (chartAltModel 2).symm (antisym ((Matrix.toBilin' M).comp chartPlus chartMinus))
lemma chartMixed_eval (M : ChartMatrix) (v : Fin 2 → ChartAxes) : chartAltModel 2 (chartMixed M) v = Matrix.toBilin' M (chartPlus (v 0)) (chartMinus (v 1)) - Matrix.toBilin' M (chartPlus (v 1)) (chartMinus (v 0)) := by rw [chartMixed,LinearEquiv.apply_symm_apply,antisym_eval]; rfl
private lemma split_block (r : ACoord ≃ₗ[ℝ] ACoord) (v : ChartAxes) : chartPlus (chartBlockChange r v) = chartHalfChange r (chartPlus v) ∧ chartMinus (chartBlockChange r v) = chartHalfChange r.symm (chartMinus v) := by simp [chartPlus,chartMinus,chartBlockChange]
/-- Ordinary transpose on the holomorphic coefficient block, inverse (no transpose) on the other side. -/
theorem chartMixed_pull (r : ACoord ≃ₗ[ℝ] ACoord) (M : ChartMatrix) : chartExteriorPull (chartBlockChange r) 2 (chartMixed M) = chartMixed ((LinearMap.toMatrix' (chartHalfChange r).toLinearMap).transpose * M * (LinearMap.toMatrix' (chartHalfChange r.symm).toLinearMap)) := by
  let P := LinearMap.toMatrix' (chartHalfChange r).toLinearMap
  let Q := LinearMap.toMatrix' (chartHalfChange r.symm).toLinearMap
  have he (v w : ChartHalf) : Matrix.toBilin' (P.transpose * M * Q) v w = Matrix.toBilin' M (chartHalfChange r v) (chartHalfChange r.symm w) := by rw [←Matrix.toBilin'_comp]; simp [P,Q]
  apply (chartAltModel 2).injective; ext v
  simp only [chartExteriorPull,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change chartAltModel 2 (chartMixed M) (fun i => chartBlockChange r (v i)) = _
  rw [chartMixed_eval,chartMixed_eval,he,he]; simp only [(split_block r _).1,(split_block r _).2]
end
end E6InstantonComplex
