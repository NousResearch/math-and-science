import Lemmas.ChartSplitAxes
namespace E6InstantonComplex
open TensorProduct
noncomputable section
private def halfC : PencilC ACoord ≃ₗ[ℂ] ChartHalf := ((Pi.basisFun ℝ (Fin 27)).baseChange ℂ).equivFun
private lemma halfC_real (v : ACoord) : halfC (pencilReal v) = fun i => (v i : ℂ) := by funext i; change ((Module.Basis.baseChange ℂ _).repr ((1:ℂ) ⊗ₜ[ℝ] v)) i = _; simp [Complex.real_smul]
def chartHalfChange (r : ACoord ≃ₗ[ℝ] ACoord) : ChartHalf ≃ₗ[ℂ] ChartHalf := halfC.symm.trans ((LinearEquiv.baseChange ℝ ℂ _ _ r).trans halfC)
lemma chartHalfChange_real (r : ACoord ≃ₗ[ℝ] ACoord) (v : ACoord) : chartHalfChange r (fun i => (v i : ℂ)) = fun i => (r v i : ℂ) := by
  rw [← halfC_real,←halfC_real]; simp only [chartHalfChange,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]; exact congrArg halfC (LinearEquiv.baseChange_tmul ℝ ℂ _ _ 1 v)
def chartBlockChange (r : ACoord ≃ₗ[ℝ] ACoord) : ChartAxes ≃ₗ[ℂ] ChartAxes := chartSplitAxes.symm.trans (((chartHalfChange r).prodCongr (chartHalfChange r.symm)).trans chartSplitAxes)
lemma chartBlock_axis (r : ACoord ≃ₗ[ℝ] ACoord) (v : ACoord) : chartBlockChange r (chartHolAxis v) = chartHolAxis (r v) := by simp [chartBlockChange,chartHolAxis,chartHalfChange_real]
lemma chartHolAxis_smul (v : ACoord) (c : ℝ) : chartHolAxis (c • v) = (c:ℂ) • chartHolAxis v := by
  rw [chartHolAxis,chartHolAxis,←map_smul]; congr 1; apply Prod.ext
  · funext i; simp [smul_eq_mul]
  · simp
lemma chartBlock_pair (r : ACoord ≃ₗ[ℝ] ACoord) (j : Fin 27) (hr : ∀ v, chartR j v = (96:ℝ) • r v) (v : ACoord) (z : PencilC V) : chartPair (chartR j v) z = 96 * chartPair v (chartOnePull (chartBlockChange r) z) := by
  rw [hr,chartPair_axis,chartPair_axis,chartHolAxis_smul,map_smul,chartOnePull,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change _ = 96 * chartCotangent z (chartBlockChange r (chartHolAxis v)); rw [chartBlock_axis]; simp [smul_eq_mul]
end
end E6InstantonComplex
