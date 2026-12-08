import Lemmas.PencilAtlasWords
namespace E6InstantonComplex
open Set exteriorPower TensorProduct
noncomputable section
abbrev ChartAxes := Fin 54 → ℂ
abbrev ChartAlt (n : ℕ) := ChartAxes [⋀^Fin n]→ₗ[ℂ] ℂ
def chartTupleIndex (n:ℕ) : IncTuple n ≃ powersetCard (Fin 54) n := Equiv.trans { toFun := fun t => OrderEmbedding.ofStrictMono t.1 t.2, invFun := fun e => ⟨e,e.strictMono⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl } powersetCard.ofFinEmbEquiv
def chartComplexCoords (ι : Type) [Fintype ι] : PencilC (EuclideanSpace ℝ ι) ≃ₗ[ℂ] (ι → ℂ) := ((EuclideanSpace.basisFun ι ℝ).toBasis.baseChange ℂ).equivFun
@[simp] lemma chartComplexCoords_real (ι : Type) [Fintype ι] (v : EuclideanSpace ℝ ι) (i:ι) : chartComplexCoords ι (pencilReal v) i = (v i : ℝ) := by
  change ((Module.Basis.baseChange ℂ _).repr ((1:ℂ) ⊗ₜ[ℝ] v)) i = _
  simp [Complex.real_smul]
def chartAltCoords (n : ℕ) : ChartAlt n ≃ₗ[ℂ] (IncTuple n → ℂ) := exteriorPower.alternatingMapLinearEquiv.trans (((Pi.basisFun ℂ (Fin 54)).exteriorPower n).dualBasis.equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ (chartTupleIndex n)))
lemma chartAltCoords_apply (n:ℕ) (f:ChartAlt n) (t:IncTuple n) : chartAltCoords n f t = f (fun i => Pi.basisFun ℂ (Fin 54) (t.1 i)) := by
  change ((Pi.basisFun ℂ (Fin 54)).exteriorPower n).dualBasis.equivFun (alternatingMapLinearEquiv f) (chartTupleIndex n t) = _
  rw [Module.Basis.dualBasis_equivFun,exteriorPower.basis_apply]
  unfold ιMulti_family
  rw [alternatingMapLinearEquiv_apply_ιMulti]
  simp [chartTupleIndex,Function.comp_def]; rfl
/-- Frozen complexified sorted forms as alternating multilinear forms on tangent coordinates. -/
def chartAltModel (n:ℕ) : PencilC (Form n) ≃ₗ[ℂ] ChartAlt n := (chartComplexCoords _).trans (chartAltCoords n).symm
lemma chartAltModel_real_apply (n : ℕ) (w : Form n) (t : IncTuple n) : chartAltModel n (pencilReal w) (fun i => Pi.basisFun ℂ (Fin 54) (t.1 i)) = (w t : ℝ) := by
  rw [← chartAltCoords_apply]; simp [chartAltModel]
def chartCotangent : PencilC V ≃ₗ[ℂ] Module.Dual ℂ ChartAxes := (chartComplexCoords _).trans (Pi.basisFun ℂ (Fin 54)).dualBasis.equivFun.symm
lemma chartCotangent_real_apply (x : V) (i : Fin 54) : chartCotangent (pencilReal x) (Pi.basisFun ℂ (Fin 54) i) = (x i : ℝ) := by
  change ((Pi.basisFun ℂ (Fin 54)).dualBasis.equivFun.symm (chartComplexCoords _ (pencilReal x))) ((Pi.basisFun ℂ (Fin 54)) i) = _
  rw [← Module.Basis.dualBasis_equivFun,LinearEquiv.apply_symm_apply,chartComplexCoords_real]
def chartAltWedge {n:ℕ} (x : Module.Dual ℂ ChartAxes) (w : ChartAlt n) : ChartAlt (n+1) := AlternatingMap.alternatizeUncurryFin (x.smulRight w)
theorem chartAltWedge_real {n:ℕ} (x:V) (w:Form n) : chartAltModel (n+1) (pencilReal (wedge1 x w)) = chartAltWedge (chartCotangent (pencilReal x)) (chartAltModel n (pencilReal w)) := by
  apply (chartAltCoords _).injective; funext t
  rw [chartAltCoords_apply,chartAltCoords_apply,chartAltModel_real_apply]
  simp only [chartAltWedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply,smul_apply,smul_eq_mul,chartCotangent_real_apply]
  change ((∑ j : Fin (n+1), (-1:ℝ) ^ j.val * x (t.1 j) * w ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩ : ℝ) : ℂ) = _
  push_cast
  apply Finset.sum_congr rfl; intro j _
  have he := chartAltModel_real_apply n w ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
  change (-1:ℂ)^j.val * _ * _ = (-1:ℤ)^j.val • ((x (t.1 j) : ℂ) * chartAltModel n (pencilReal w) (fun i => Pi.basisFun ℂ (Fin 54) ((t.1 ∘ j.succAbove) i)))
  rw [he,zsmul_eq_mul]; push_cast; ring
/-- Pullback by an arbitrary invertible complex change of tangent variables. -/
def chartAltPull (g : ChartAxes ≃ₗ[ℂ] ChartAxes) (n : ℕ) : ChartAlt n ≃ₗ[ℂ] ChartAlt n where
  toFun w := w.compLinearMap g.toLinearMap
  invFun w := w.compLinearMap g.symm.toLinearMap
  left_inv w := by ext v; simp [AlternatingMap.compLinearMap_apply]
  right_inv w := by ext v; simp [AlternatingMap.compLinearMap_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def chartExteriorPull (g : ChartAxes ≃ₗ[ℂ] ChartAxes) (n : ℕ) := (chartAltModel n).trans ((chartAltPull g n).trans (chartAltModel n).symm)
def chartOnePull (g : ChartAxes ≃ₗ[ℂ] ChartAxes) := chartCotangent.trans (g.dualMap.trans chartCotangent.symm)
end
end E6InstantonComplex
