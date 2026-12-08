import Lemmas.QcProfile
namespace E7Su8InstantonComplex
noncomputable def qcProj (w : QcWeight) : CF 4 →ₗ[ℂ] CF 4 where
  toFun a t := if qcRow t = w then a t else 0
  map_add' a b := by funext t; by_cases h : qcRow t = w <;> simp [h]
  map_smul' r a := by funext t; by_cases h : qcRow t = w <;> simp [h]
private theorem proj_col (d : Bool) (p : QcIx) (w : QcWeight) : qcProj w (qcCol d p) = if qcSource p = w then qcCol d p else 0 := by
  funext t; by_cases hv : qcCol d p t = 0
  · by_cases h : qcSource p = w <;> simp [qcProj,h,hv]
  · have hh := qc_column_profile d p t hv; by_cases h : qcSource p = w <;> simp [qcProj,hh,h]
theorem qc_block_project (d : Bool) (w : QcWeight) : qcBlock d w = (qcSpace d).map (qcProj w) := by
  rw [qc_coord_span,Submodule.map_span]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; change qcSource p = w at hp; apply Submodule.subset_span; exact ⟨_,⟨p,rfl⟩,by simp [proj_col,hp]⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨p,rfl⟩,rfl⟩; rw [proj_col]; split <;> rename_i h
    · exact Submodule.subset_span ⟨p,h,rfl⟩
    · exact Submodule.zero_mem _
theorem qc_block_transport (d : Bool) (e : CF 4 ≃ₗ[ℂ] CF 4) (hS : (qcSpace d).map e.toLinearMap = qcSpace d) (w v : QcWeight) (h : e.toLinearMap.comp (qcProj w) = (qcProj v).comp e.toLinearMap) : Module.finrank ℂ (qcBlock d w) = Module.finrank ℂ (qcBlock d v) := by
  have he : (qcBlock d w).map e.toLinearMap = qcBlock d v := by rw [qc_block_project,qc_block_project,←Submodule.map_comp,h,Submodule.map_comp,hS]
  rw [←he]; exact (LinearEquiv.finrank_eq (e.submoduleMap (qcBlock d w)))
end E7Su8InstantonComplex
