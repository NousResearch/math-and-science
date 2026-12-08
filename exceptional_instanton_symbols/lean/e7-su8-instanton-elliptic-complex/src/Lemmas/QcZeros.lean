import Lemmas.QcLookup
namespace E7Su8InstantonComplex
private theorem kill (v : CF 3) : erase 0 (cwedge (Pi.single 0 1) v) = 0 := by
  funext t; change (if ∃ j,t.val j=0 then 0 else cwedge _ _ t) = 0
  split <;> rename_i h
  · rfl
  · simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk]; apply Finset.sum_eq_zero; intro j _; have hj : t.val j ≠ 0 := fun e => h ⟨j,e⟩; simp [Pi.single_apply,hj]
private theorem checked (w : QcWeight) (hz : (qcList (qcPack w)).all (fun x => x.1==0) = true) : Module.finrank ℂ (qcBlock true w) = 0 := by
  have h : qcBlock true w = ⊥ := by
    apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; have h0 := beq_iff_eq.mp (List.all_eq_true.mp hz _ (qc_list_cover p hp)); change p.1.val 0=0 at h0
    change erase 0 (cwedge (Pi.single (p.1.val 0) 1) _) ∈ (⊥ : Submodule ℂ (CF 4)); rw [h0,kill]; exact Submodule.zero_mem _
  rw [h,finrank_bot]
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option Elab.async false
theorem qc_deleted_zeros : Module.finrank ℂ (qcBlock true ![2,3,3,4,0,1,1,2]) = 0 ∧ Module.finrank ℂ (qcBlock true ![2,3,3,4,1,1,1,1]) = 0 ∧ Module.finrank ℂ (qcBlock true ![3,3,3,3,0,1,1,2]) = 0 ∧ Module.finrank ℂ (qcBlock true ![3,3,3,3,1,1,1,1]) = 0 := by
  refine ⟨checked _ ?_,checked _ ?_,checked _ ?_,checked _ ?_⟩ <;> decide +kernel
end E7Su8InstantonComplex
