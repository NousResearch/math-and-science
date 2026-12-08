import Lemmas.TraceTensorBridge
namespace E6InstantonComplex
open scoped TensorProduct
noncomputable def traceAxis (i j : Fin 54) : TraceTensor := eVec i ⊗ₜ[ℝ] traceOne (eVec j)
def TraceAxisCubic : Prop := ∀ i j : Fin 54, let z := traceAxis i j; traceD (traceD (traceD z)) = (100:ℝ) • traceD (traceD z) - (900:ℝ) • traceD z
lemma traceCubic_of_axes (hc : TraceAxisCubic) : TraceCubicIdentity := by
  let f : Module.End ℝ TraceTensor := traceD.comp (traceD.comp traceD)
  let g : Module.End ℝ TraceTensor := (100:ℝ) • (traceD.comp traceD) - (900:ℝ) • traceD
  let b := (EuclideanSpace.basisFun (Fin 54) ℝ).toBasis
  have hb (i : Fin 54) : b i = eVec i := by simp [b,EuclideanSpace.basisFun_apply,eVec]
  have h : f = g := by
    apply TensorProduct.ext
    apply b.ext
    intro i
    apply (b.map traceOne.toLinearEquiv).ext
    intro j
    change f (b i ⊗ₜ[ℝ] traceOne (b j)) = g (b i ⊗ₜ[ℝ] traceOne (b j))
    rw [hb,hb]; exact hc i j
  intro z
  exact LinearMap.congr_fun h z
/-- The order of the four factors is crossed, not the Gram entry of the uncrossed axes. -/
theorem traceCross_mixed (x y : V) (u v : Form 1) : inner ℝ (traceCross (x ⊗ₜ[ℝ] u)) (y ⊗ₜ[ℝ] v) = inner ℝ (e6u1Subspace.orthogonalProjectionOnto (wedge1 y u)) (e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)) := by
  let P (x : V) (u : Form 1) := e6u1Subspace.orthogonalProjectionOnto (wedge1 x u)
  have he (a : e6u1Subspace) (s : V) (w : Form 1) : inner ℝ (traceK a s) w = inner ℝ a (P s w) := (LinearMap.adjoint_inner_left (wedge1 s) w a.val).trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left a _).symm
  have he' (a : e6u1Subspace) (s : V) (w : Form 1) : inner ℝ w (traceK a s) = inner ℝ (P s w) a := (real_inner_comm _ _).symm.trans ((he a s w).trans (real_inner_comm _ _).symm)
  unfold traceCross
  rw [LinearMap.sum_apply, sum_inner]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.inner_tmul, LinearMap.adjoint_inner_left, he, he']
  exact traceONB.sum_inner_mul_inner (P y u) (P x v)
/-- Reconstruction by Gram-dual frozen columns gives every coefficient without computing an orthonormal basis. -/
theorem traceCross_gram {ι : Type*} [Fintype ι] (g h : ι → e6u1Subspace) (hf : ∀ a : e6u1Subspace, ∑ i, inner ℝ a (g i) • h i = a) (x y : V) (u v : Form 1) : inner ℝ (traceCross (x ⊗ₜ[ℝ] u)) (y ⊗ₜ[ℝ] v) = ∑ i, inner ℝ (wedge1 y u) (g i : Form 2) * inner ℝ (h i : Form 2) (wedge1 x v) := by
  rw [traceCross_mixed, ← hf (e6u1Subspace.orthogonalProjectionOnto (wedge1 y u)), sum_inner]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, Submodule.coe_smul_of_tower, real_inner_smul_left]
end E6InstantonComplex
