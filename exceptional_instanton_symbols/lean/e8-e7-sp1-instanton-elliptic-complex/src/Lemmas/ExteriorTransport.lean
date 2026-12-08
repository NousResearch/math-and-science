import Lemmas.ExteriorScalar
import Lemmas.ExteriorPull
namespace E8E7Sp1InstantonComplex.Transport
noncomputable section
open Module LinearMap
abbrev SuccC {k} (S : Submodule ℂ (CF k)) := Submodule.span ℂ {z | ∃ (x : CV) (u : CF k), u ∈ S ∧ z = cwedge k x u}
abbrev SuccR {k} (S : Submodule ℝ (Form k)) := Submodule.span ℝ {z | ∃ (x : V) (u : Form k), u ∈ S ∧ z = wedge1 x u}
private def wedgeL (k : ℕ) : CV →ₗ[ℂ] CF k →ₗ[ℂ] CF (k+1) where
  toFun := cwedge k
  map_add' x y := by ext a t; simp [cwedge,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' c x := by ext a t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
theorem extend_succ {k} (S : Submodule ℝ (Form k)) : extend (SuccR S) = SuccC (extend S) := by
  apply le_antisymm
  · rw [extend_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,a,ha,rfl⟩,rfl⟩; rw [incl_wedge]; exact Submodule.subset_span ⟨incl x,incl a,incl_mem.mpr ha,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨x,a,ha,rfl⟩
    have base (v : V) (w : Form k) (hw : w ∈ S) : cwedge k (incl v) (incl w) ∈ extend (SuccR S) := by
      rw [←incl_wedge]; exact incl_mem.mpr (Submodule.subset_span ⟨v,w,hw,rfl⟩)
    have hreal (v : V) : cwedge k (incl v) a ∈ extend (SuccR S) := by
      rw [incl_decomp a,map_add,map_smul]; exact Submodule.add_mem _ (base v _ ha.1) (Submodule.smul_mem _ _ (base v _ ha.2))
    change wedgeL k x a ∈ _; rw [incl_decomp x,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    exact Submodule.add_mem _ (hreal _) (Submodule.smul_mem _ _ (hreal _))
theorem pull_succ {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℂ (CF k)) : (SuccC S).map (pull e (k+1)).toLinearMap = SuccC (S.map (pull e k).toLinearMap) := by
  rw [Submodule.map_span]; congr 1; ext z; constructor
  · rintro ⟨_,⟨x,a,ha,rfl⟩,rfl⟩; exact ⟨pull1 e x,pull e k a,Submodule.mem_map_of_mem ha,pull_wedge e x a⟩
  · rintro ⟨x,_,⟨a,ha,rfl⟩,rfl⟩; obtain ⟨v,rfl⟩ := (pull1 e).surjective x
    exact ⟨_,⟨v,a,ha,rfl⟩,pull_wedge e v a⟩
theorem pull_range {k} (e : CV ≃ₗ[ℂ] CV) (x : CV) : (cwedge k x).range.map (pull e (k+1)).toLinearMap = (cwedge k (pull1 e x)).range := by
  ext z; constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩; exact ⟨pull e k a,(pull_wedge e x a).symm⟩
  · rintro ⟨a,rfl⟩; obtain ⟨b,rfl⟩ := (pull e k).surjective a
    exact ⟨_,⟨b,rfl⟩,pull_wedge e x b⟩
def transported {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℝ (Form k)) := (extend S).map (pull e k).toLinearMap
theorem tr_succ {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℝ (Form k)) : transported e (SuccR S) = SuccC (transported e S) := by rw [transported,extend_succ,pull_succ]; rfl
theorem tr_dim {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℝ (Form k)) : finrank ℝ S = finrank ℂ (transported e S) := by
  classical
  exact (extend_dim S).trans (Submodule.equivMapOfInjective _ (pull e k).injective _).finrank_eq
theorem tr_rank {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℝ (Form (k+1))) (x : V) : finrank ℝ ↥(S ⊔ (wedge1 (k:=k) x).range) - finrank ℝ S = finrank ℂ ↥(transported e S ⊔ (cwedge k (pull1 e (incl x))).range) - finrank ℂ (transported e S) := by
  classical
  rw [tr_dim e (S ⊔ _),tr_dim e S,transported,extend_sup,Submodule.map_sup,extend_range,pull_range]
  rfl
end
end E8E7Sp1InstantonComplex.Transport
