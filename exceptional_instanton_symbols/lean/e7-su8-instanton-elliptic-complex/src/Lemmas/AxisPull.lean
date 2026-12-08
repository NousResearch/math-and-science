import Lemmas.SplitDefs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
namespace E7Su8InstantonComplex
noncomputable section
abbrev AxisV := Fin 70 → ℂ
abbrev AxisAlt (k : ℕ) := AxisV [⋀^Fin k]→ₗ[ℂ] ℂ
abbrev AxisCb := Pi.basisFun ℂ (Fin 70)
private def AxisDel {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
private def AxisTupleEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 70) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun t := ⟨t,t.strictMono⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def AxisAltIdx (k : ℕ) := (AxisTupleEmb k).trans Set.powersetCard.ofFinEmbEquiv
def AxisCfAlt (k : ℕ) : CF k ≃ₗ[ℂ] AxisAlt k := ((Module.Basis.exteriorPower k AxisCb).reindex (AxisAltIdx k).symm).constr ℂ ≪≫ₗ exteriorPower.alternatingMapLinearEquiv.symm
theorem AxisCfApply {k} (a : CF k) (t : IncTuple k) : AxisCfAlt k a (AxisCb ∘ t.val) = a t := by
  change ((Module.Basis.exteriorPower k AxisCb).reindex (AxisAltIdx k).symm).constr ℂ a (exteriorPower.ιMulti ℂ k (AxisCb ∘ t.val)) = a t
  convert Module.Basis.constr_basis ((Module.Basis.exteriorPower k AxisCb).reindex (AxisAltIdx k).symm) ℂ a t using 2
  simp [Module.Basis.reindex_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,AxisAltIdx,AxisTupleEmb]; rfl
theorem AxisCfInv {k} (a : AxisAlt k) (t : IncTuple k) : (AxisCfAlt k).symm a t = a (AxisCb ∘ t.val) := by simpa using (AxisCfApply ((AxisCfAlt k).symm a) t).symm
abbrev AxisPull (e : AxisV ≃ₗ[ℂ] AxisV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := AxisCfAlt k ≪≫ₗ AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm ≪≫ₗ (AxisCfAlt k).symm
private def AxisPull1 (e : AxisV ≃ₗ[ℂ] AxisV) : AxisV ≃ₗ[ℂ] AxisV := AxisCb.constr ℂ ≪≫ₗ (e.symm.arrowCongr (LinearEquiv.refl ℂ ℂ)) ≪≫ₗ (AxisCb.constr ℂ).symm
theorem AxisPullApply {k} (e : AxisV ≃ₗ[ℂ] AxisV) (a : CF k) (t : IncTuple k) : AxisPull e k a t = AxisCfAlt k a (fun j => e (AxisCb (t.val j))) := AxisCfInv _ _
private theorem AxisCfWedge {k} (z : AxisV) (a : CF k) : AxisCfAlt (k+1) (cwedge z a) = AlternatingMap.alternatizeUncurryFin ((AxisCb.constr ℂ z).smulRight (AxisCfAlt k a)) := by
  apply (AxisCfAlt (k+1)).symm.injective; ext t
  rw [LinearEquiv.symm_apply_apply,AxisCfInv,AlternatingMap.alternatizeUncurryFin_apply]
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * a (AxisDel t j)) = _
  apply Finset.sum_congr rfl; intro j _
  change _ = _ • (((AxisCb.constr ℂ z) (AxisCb (t.val j))) • ((AxisCfAlt k a) (AxisCb ∘ (AxisDel t j).val)))
  rw [AxisCfApply,Module.Basis.constr_basis]; simp [mul_assoc]
private theorem AxisPullWedge {k} (e : AxisV ≃ₗ[ℂ] AxisV) (z : AxisV) (a : CF k) : AxisPull e (k+1) (cwedge z a) = cwedge (AxisPull1 e z) (AxisPull e k a) := by
  funext t
  rw [AxisPullApply,AxisCfWedge,AlternatingMap.alternatizeUncurryFin_apply]
  change _ = ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * AxisPull1 e z (t.val j) * AxisPull e k a (AxisDel t j)
  apply Finset.sum_congr rfl; intro j _; rw [AxisPullApply]
  change (-1:ℤ)^(j:ℕ) • ((AxisCb.constr ℂ z (e (AxisCb (t.val j)))) • (AxisCfAlt k a (fun r => e (AxisCb ((AxisDel t j).val r))))) = _ * (AxisCb.constr ℂ z (e (AxisCb (t.val j)))) * _
  simp [mul_assoc]
theorem AxisPullSucc {k} (e : AxisV ≃ₗ[ℂ] AxisV) (S : Submodule ℂ (CF k)) : (csucc S).map (AxisPull e (k+1)).toLinearMap = csucc (S.map (AxisPull e k).toLinearMap) := by
  unfold csucc; rw [Submodule.map_iSup]
  have he (z : AxisV) : (S.map (cwedge z)).map (AxisPull e (k+1)).toLinearMap = (S.map (AxisPull e k).toLinearMap).map (cwedge (AxisPull1 e z)) := by
    ext y; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(AxisPullWedge e z a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,AxisPullWedge e z a⟩
  simp_rw [he]
  apply le_antisymm
  · apply iSup_le; intro z; exact le_iSup (fun u : AxisV => (S.map (AxisPull e k).toLinearMap).map (cwedge u)) (AxisPull1 e z)
  · apply iSup_le; intro z; obtain ⟨u,rfl⟩ := (AxisPull1 e).surjective z; exact le_iSup (fun u : AxisV => (S.map (AxisPull e k).toLinearMap).map (cwedge (AxisPull1 e u))) u
end
end E7Su8InstantonComplex
