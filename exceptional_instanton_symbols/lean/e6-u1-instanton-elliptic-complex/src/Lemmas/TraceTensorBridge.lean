import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
open scoped TensorProduct
abbrev TraceTensor := V ⊗[ℝ] Form 1
def traceWedge : V →ₗ[ℝ] Form 1 →ₗ[ℝ] Form 2 where
  toFun x := wedge1 x
  map_add' x y := by ext v t; simp [wedge1,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by ext v t; simp [wedge1]; ring
def traceK (a : e6u1Subspace) : V →ₗ[ℝ] Form 1 where
  toFun x := (traceWedge x).adjoint (a : Form 2)
  map_add' x y := by simp
  map_smul' r x := by simp
abbrev traceONB := stdOrthonormalBasis ℝ e6u1Subspace
def traceCross : Module.End ℝ TraceTensor := ∑ i, (TensorProduct.map (traceK (traceONB i)).adjoint (traceK (traceONB i))).comp (TensorProduct.comm ℝ V (Form 1)).toLinearMap
lemma traceCross_pure (x : V) (v : Form 1) : inner ℝ (traceCross (x ⊗ₜ[ℝ] v)) (x ⊗ₜ[ℝ] v) = ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)‖^2 := by
  let p := e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)
  have he (a : e6u1Subspace) : inner ℝ (traceK a x) v = inner ℝ a p := (LinearMap.adjoint_inner_left (wedge1 x) v a.val).trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left a _).symm
  have he' (a : e6u1Subspace) : inner ℝ v (traceK a x) = inner ℝ p a := (real_inner_comm _ _).symm.trans ((he a).trans (real_inner_comm _ _).symm)
  unfold traceCross
  rw [LinearMap.sum_apply, sum_inner]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.inner_tmul, LinearMap.adjoint_inner_left, he, he']
  exact (traceONB.sum_inner_mul_inner p p).trans (real_inner_self_eq_norm_sq p)
def traceTuple : Fin 54 ≃ IncTuple 1 where
  toFun i := ⟨fun _ => i,fun a b h => by omega⟩
  invFun t := t.1 0
  left_inv _ := rfl
  right_inv t := by apply Subtype.ext; funext j; fin_cases j; rfl
def traceOne := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ traceTuple
def traceJraw : Module.End ℝ V where
  toFun x := (EuclideanSpace.equiv (Fin 54) ℝ).symm fun i => if h : i.val < 27 then - x ⟨27+i.val,by omega⟩ else x ⟨i.val-27,by omega⟩
  map_add' x y := by ext i; by_cases h : i.val < 27 <;> simp [h,add_comm]
  map_smul' r x := by ext i; by_cases h : i.val < 27 <;> simp [h]
def traceJ : Module.End ℝ V := (1/2:ℝ) • (traceJraw - traceJraw.adjoint)
lemma traceJ_diag (x : V) : inner ℝ (traceJ x) x = 0 := by
  simp only [traceJ, LinearMap.smul_apply, LinearMap.sub_apply, real_inner_smul_left,inner_sub_left,LinearMap.adjoint_inner_left]
  rw [real_inner_comm (traceJraw x) x]; ring
def traceJOne : Module.End ℝ (Form 1) := traceOne.toLinearEquiv.conj traceJ
def traceLeftJ : Module.End ℝ TraceTensor := TensorProduct.map traceJ (LinearMap.id : Module.End ℝ (Form 1))
def traceD0 : Module.End ℝ TraceTensor := (7:ℝ) • (LinearMap.id - TensorProduct.map traceJ traceJOne) - (27:ℝ) • (traceCross + traceLeftJ.adjoint.comp (traceCross.comp traceLeftJ))
def traceD : Module.End ℝ TraceTensor := (1/2:ℝ) • (traceD0 + traceD0.adjoint)
lemma traceD_symmetric : traceD.IsSymmetric := by
  intro z w
  simp only [traceD, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left, real_inner_smul_right,inner_add_left,inner_add_right,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]; ring
lemma traceD_rayleigh (x : V) (v : Form 1) : inner ℝ (traceD (x ⊗ₜ[ℝ] v)) (x ⊗ₜ[ℝ] v) = 7 * ‖x‖^2 * ‖v‖^2 - 27 * (‖e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)‖^2 + ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 (traceJ x) v)‖^2) := by
  have hh (z : TraceTensor) : inner ℝ (traceD z) z = inner ℝ (traceD0 z) z := by
    simp only [traceD,LinearMap.smul_apply, LinearMap.add_apply,real_inner_smul_left,inner_add_left, LinearMap.adjoint_inner_left]; rw [real_inner_comm (traceD0 z) z]; ring
  rw [hh]
  simp only [traceD0, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.add_apply,LinearMap.comp_apply,inner_sub_left,inner_add_left,real_inner_smul_left,LinearMap.adjoint_inner_left,traceLeftJ,TensorProduct.map_tmul,TensorProduct.inner_tmul,traceJ_diag, zero_mul, sub_zero,traceCross_pure,real_inner_self_eq_norm_sq]; ring
lemma traceCubic_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Module.End ℝ E) (hs : D.IsSymmetric) (hc : ∀ z, D (D (D z)) = (100:ℝ) • D (D z) - (900:ℝ) • D z) (z : E) : 0 ≤ inner ℝ (D z) z := by
  have h1 := hs (D (D z)) z
  have h2 := hs (D (D z)) (D z)
  rw [hc, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h1 h2
  have h0 := hs (D z) z
  have h3 := real_inner_self_nonneg (x := D (D z) - (90:ℝ) • D z)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left] at h3
  have hh : inner ℝ (D z) (D (D z)) = inner ℝ (D (D z)) (D z) := real_inner_comm _ _
  linarith [real_inner_self_nonneg (x := D z)]
def TraceCubicIdentity : Prop := ∀ z : TraceTensor, traceD (traceD (traceD z)) = (100:ℝ) • traceD (traceD z) - (900:ℝ) • traceD z
theorem traceProjection_of_cubic (hc : TraceCubicIdentity) (x : V) (v : Form 1) : ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 x v)‖^2 ≤ (7/27:ℝ)*‖x‖^2*‖v‖^2 := by
  have h := traceCubic_nonneg traceD traceD_symmetric hc (x ⊗ₜ[ℝ] v)
  rw [traceD_rayleigh] at h
  linarith [sq_nonneg ‖e6u1Subspace.orthogonalProjectionOnto (wedge1 (traceJ x) v)‖]
end
end E6InstantonComplex
