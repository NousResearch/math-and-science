import Lemmas.ScalarExtension
import Lemmas.PullForms
namespace E8So16InstantonComplex
noncomputable section
open Module LinearMap
def rStep {k : ℕ} (A : Submodule ℝ (Form k)) : Submodule ℝ (Form (k+1)) := Submodule.span ℝ {z | ∃ (x : V) (u : Form k), u ∈ A ∧ z = wedge1 x u}
def cStep {k : ℕ} (A : Submodule ℂ (CF k)) : Submodule ℂ (CF (k+1)) := Submodule.span ℂ {z | ∃ (x : CV) (u : CF k), u ∈ A ∧ z = cwedge k x u}
def cwedgeLeft {k : ℕ} (u : CF k) : CV →ₗ[ℂ] CF (k+1) where
  toFun x := cwedge k x u
  map_add' x y := by ext t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
lemma extSpace_step {k} (A : Submodule ℝ (Form k)) : extSpace (rStep A) = cStep (extSpace A) := by
  apply le_antisymm
  · unfold rStep; rw [extSpace_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,u,hu,rfl⟩,rfl⟩; exact Submodule.subset_span ⟨castTuple x,castTuple u,castTuple_mem hu,castTuple_wedge x u⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨z,u,hu,rfl⟩
    have h (x : V) : cwedge k (castTuple x) u ∈ extSpace (rStep A) := by
      have H : A.map (wedge1 x) ≤ rStep A := by rintro _ ⟨v,hv,rfl⟩; exact Submodule.subset_span ⟨x,v,hv,rfl⟩
      have H' := extSpace_mono H
      rw [extSpace_map _ _ _ (castTuple_wedge x)] at H'
      exact H' (Submodule.mem_map_of_mem hu)
    have hz : z ∈ extSpace (⊤ : Submodule ℝ V) := extSpace_top ▸ Submodule.mem_top
    have hin : extSpace (⊤ : Submodule ℝ V) ≤ (extSpace (rStep A)).comap (cwedgeLeft u) := extSpace_le (fun x _ => h x)
    exact hin hz
lemma pullOne_inverse (e : CV ≃ₗ[ℂ] CV) (x : CV) : pullOne e (pullOne e.symm x) = x := by
  let p := csBasis.constr ℂ x
  have h : csBasis.constr ℂ (pullOne e.symm x) = p.comp e.symm.toLinearMap := by
    apply csBasis.ext; intro i; rw [Module.Basis.constr_basis]; rfl
  funext i; change csBasis.constr ℂ (pullOne e.symm x) (e (csBasis i)) = _
  rw [h]; change p (e.symm (e (csBasis i))) = _
  rw [e.symm_apply_apply]; exact csBasis.constr_basis ℂ _ _
lemma pullStep {k} (e : CV ≃ₗ[ℂ] CV) (A : Submodule ℂ (CF k)) : (cStep A).map (pullForms e (k+1)).toLinearMap = cStep (A.map (pullForms e k).toLinearMap) := by
  unfold cStep; rw [Submodule.map_span]; apply congrArg (Submodule.span ℂ); ext z; constructor
  · rintro ⟨_,⟨x,u,hu,rfl⟩,rfl⟩; exact ⟨pullOne e x,pullForms e k u,Submodule.mem_map_of_mem hu,pullForms_wedge k e x u⟩
  · rintro ⟨x,_,⟨u,hu,rfl⟩,rfl⟩; exact ⟨_,⟨pullOne e.symm x,u,hu,rfl⟩,by simp only [LinearEquiv.coe_coe,pullForms_wedge,pullOne_inverse]⟩
lemma extSpace_so16 : extSpace so16Subspace = Submodule.span ℂ (Set.range (fun g : Fin 120 => fun t : IncTuple 2 => (so16Entry g (t.1 0) (t.1 1) : ℂ))) := by
  rw [so16Subspace,extSpace_span,← Set.range_comp]
  congr 2
lemma pullStep_real {k} (e : CV ≃ₗ[ℂ] CV) (A : Submodule ℝ (Form k)) (P : Submodule ℂ (CF k)) (h : P.map (pullForms e k).toLinearMap = extSpace A) : (cStep P).map (pullForms e (k+1)).toLinearMap = extSpace (rStep A) := by rw [pullStep,h,extSpace_step]
end
end E8So16InstantonComplex
