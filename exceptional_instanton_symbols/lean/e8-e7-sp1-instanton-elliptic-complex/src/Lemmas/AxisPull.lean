import Lemmas.SplitModel
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
namespace E8E7Sp1InstantonComplex
noncomputable section
abbrev AxisAlt (k : ℕ) := CV [⋀^Fin k]→ₗ[ℂ] ℂ
abbrev AxisCb := Pi.basisFun ℂ (Fin 112)
private def AxisDel {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
private def AxisTupleEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 112) where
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
abbrev AxisPull (e : CV ≃ₗ[ℂ] CV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := AxisCfAlt k ≪≫ₗ AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm ≪≫ₗ (AxisCfAlt k).symm
def AxisPull1 (e : CV ≃ₗ[ℂ] CV) : CV ≃ₗ[ℂ] CV := AxisCb.constr ℂ ≪≫ₗ (e.symm.arrowCongr (LinearEquiv.refl ℂ ℂ)) ≪≫ₗ (AxisCb.constr ℂ).symm
theorem AxisPullApply {k} (e : CV ≃ₗ[ℂ] CV) (a : CF k) (t : IncTuple k) : AxisPull e k a t = AxisCfAlt k a (fun j => e (AxisCb (t.val j))) := AxisCfInv _ _
theorem AxisCfWedge {k} (z : CV) (a : CF k) : AxisCfAlt (k+1) (cwedge k z a) = AlternatingMap.alternatizeUncurryFin ((AxisCb.constr ℂ z).smulRight (AxisCfAlt k a)) := by
  apply (AxisCfAlt (k+1)).symm.injective; ext t
  rw [LinearEquiv.symm_apply_apply,AxisCfInv,AlternatingMap.alternatizeUncurryFin_apply]
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * a (AxisDel t j)) = _
  apply Finset.sum_congr rfl; intro j _
  change _ = _ • (((AxisCb.constr ℂ z) (AxisCb (t.val j))) • ((AxisCfAlt k a) (AxisCb ∘ (AxisDel t j).val)))
  rw [AxisCfApply,Module.Basis.constr_basis]; simp [mul_assoc]
theorem AxisPullWedge {k} (e : CV ≃ₗ[ℂ] CV) (z : CV) (a : CF k) : AxisPull e (k+1) (cwedge k z a) = cwedge k (AxisPull1 e z) (AxisPull e k a) := by
  funext t
  rw [AxisPullApply,AxisCfWedge,AlternatingMap.alternatizeUncurryFin_apply]
  change _ = ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * AxisPull1 e z (t.val j) * AxisPull e k a (AxisDel t j)
  apply Finset.sum_congr rfl; intro j _; rw [AxisPullApply]
  change (-1:ℤ)^(j:ℕ) • ((AxisCb.constr ℂ z (e (AxisCb (t.val j)))) • (AxisCfAlt k a (fun r => e (AxisCb ((AxisDel t j).val r))))) = _ * (AxisCb.constr ℂ z (e (AxisCb (t.val j)))) * _
  simp [mul_assoc]
theorem axis_pull_ideal (e : CV ≃ₗ[ℂ] CV) (b : Bool) (h2 : (splitIdeal b 2).map (AxisPull e 2).toLinearMap ≤ splitIdeal b 2) (k : ℕ) : (splitIdeal b k).map (AxisPull e k).toLinearMap = splitIdeal b k := by
  apply Submodule.eq_of_le_of_finrank_le _ ((Submodule.equivMapOfInjective _ (AxisPull e k).injective _).finrank_eq.le)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [splitIdeal]
    | 1 => simp [splitIdeal]
    | 2 => exact h2
    | n+3 =>
      have hn := ih (n+2) (by omega)
      rw [splitIdeal,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨z,a,ha,rfl⟩,rfl⟩
      change AxisPull e (n+3) (cwedge _ z a) ∈ _
      rw [AxisPullWedge]
      apply Submodule.subset_span
      exact ⟨_,_,hn ⟨a,ha,rfl⟩,rfl⟩
end
end E8E7Sp1InstantonComplex
