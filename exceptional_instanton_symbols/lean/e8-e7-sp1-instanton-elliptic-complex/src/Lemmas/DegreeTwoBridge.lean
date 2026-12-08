import Lemmas.ExteriorTransport
import Lemmas.CompactProjectedRanks
namespace E8E7Sp1InstantonComplex.Transport
open Module LinearMap
noncomputable section
private theorem full_dim (f k) : idealDim f k false = finrank ℂ (splitIdeal f k) := by
  have h : rowFilter (k:=k) (notDeleted false) = LinearMap.id := by ext a t; simp [rowFilter,notDeleted]
  unfold idealDim; rw [h,Submodule.map_id]
private theorem tr_bot (e : CV ≃ₗ[ℂ] CV) (k) : transported e (⊥ : Submodule ℝ (Form k)) = ⊥ := by
  have h : extend (⊥ : Submodule ℝ (Form k)) = ⊥ := by
    apply le_antisymm _ bot_le
    apply extend_le.mpr; intro v hv; simp only [Submodule.mem_bot] at hv; subst v; rfl
  simp [transported,h]
theorem bridge_of_degree_two (e : CV ≃ₗ[ℂ] CV) (h7 : transported e e7Subspace = splitIdeal true 2) (hF : transported e e7sp1Subspace = splitIdeal false 2) : SplitBridge := by
  have h3' : transported e W3_e7 = splitIdeal true 3 := by
    change transported e (SuccR e7Subspace) = _; rw [tr_succ,h7]; rfl
  have h3 : transported e W3 = splitIdeal false 3 := by
    change transported e (SuccR e7sp1Subspace) = _; rw [tr_succ,hF]; rfl
  have h4 : transported e W4 = splitIdeal false 4 := by
    change transported e (SuccR W3) = _; rw [tr_succ,h3]; rfl
  unfold SplitBridge; simp only [full_dim]
  refine ⟨by rw [tr_dim e _,h7],by rw [tr_dim e _,hF],by rw [tr_dim e _,h3'],by rw [tr_dim e _,h3],fun x => pull1 e (incl x),fun _ hx => (pull1 e).map_ne_zero_iff.mpr (incl_ne_zero hx),?_⟩
  intro x; obtain ⟨h1,h2,h₃⟩ := projected_raw_ranks x
  refine ⟨?_,?_,?_,?_⟩
  · have h := tr_rank (k:=0) e ⊥ x
    rw [tr_bot,sup_of_le_right bot_le,finrank_bot,Nat.sub_zero] at h
    exact h
  · rw [h1,tr_rank e e7sp1Subspace x,hF]; rfl
  · rw [h2,tr_rank e W3 x,h3]; rfl
  · rw [h₃,tr_rank e W4 x,h4]; rfl
end
end E8E7Sp1InstantonComplex.Transport
