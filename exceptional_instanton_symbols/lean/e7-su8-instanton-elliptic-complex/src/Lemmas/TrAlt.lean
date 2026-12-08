import Lemmas.SplitDefs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
namespace E7Su8InstantonComplex
noncomputable section
abbrev TrCV := Fin 70 → ℂ
abbrev TrAltCF (k : ℕ) := TrCV [⋀^Fin k]→ₗ[ℂ] ℂ
abbrev trCB := Pi.basisFun ℂ (Fin 70)
private def delT {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
private def tupleEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 70) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun t := ⟨t,t.strictMono⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def altIdx (k : ℕ) := (tupleEmb k).trans Set.powersetCard.ofFinEmbEquiv
def trAlt (k : ℕ) : CF k ≃ₗ[ℂ] TrAltCF k := ((Module.Basis.exteriorPower k trCB).reindex (altIdx k).symm).constr ℂ ≪≫ₗ exteriorPower.alternatingMapLinearEquiv.symm
theorem trAlt_apply {k} (a : CF k) (t : IncTuple k) : trAlt k a (trCB ∘ t.val) = a t := by
  change ((Module.Basis.exteriorPower k trCB).reindex (altIdx k).symm).constr ℂ a (exteriorPower.ιMulti ℂ k (trCB ∘ t.val)) = a t
  convert Module.Basis.constr_basis ((Module.Basis.exteriorPower k trCB).reindex (altIdx k).symm) ℂ a t using 2
  simp [Module.Basis.reindex_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,altIdx,tupleEmb]; rfl
theorem trAlt_inv {k} (a : TrAltCF k) (t : IncTuple k) : (trAlt k).symm a t = a (trCB ∘ t.val) := by simpa using (trAlt_apply ((trAlt k).symm a) t).symm
abbrev trPull (e : TrCV ≃ₗ[ℂ] TrCV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := trAlt k ≪≫ₗ AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm ≪≫ₗ (trAlt k).symm
def trPull1 (e : TrCV ≃ₗ[ℂ] TrCV) : TrCV ≃ₗ[ℂ] TrCV := trCB.constr ℂ ≪≫ₗ (e.symm.arrowCongr (LinearEquiv.refl ℂ ℂ)) ≪≫ₗ (trCB.constr ℂ).symm
theorem trPull_apply {k} (e : TrCV ≃ₗ[ℂ] TrCV) (a : CF k) (t : IncTuple k) : trPull e k a t = trAlt k a (fun j => e (trCB (t.val j))) := trAlt_inv _ _
theorem trAlt_wedge {k} (z : TrCV) (a : CF k) : trAlt (k+1) (cwedge z a) = AlternatingMap.alternatizeUncurryFin ((trCB.constr ℂ z).smulRight (trAlt k a)) := by
  apply (trAlt (k+1)).symm.injective
  ext t
  rw [LinearEquiv.symm_apply_apply,trAlt_inv,AlternatingMap.alternatizeUncurryFin_apply]
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * a (delT t j)) = _
  apply Finset.sum_congr rfl; intro j _
  change _ = _ • (((trCB.constr ℂ z) (trCB (t.val j))) • ((trAlt k a) (trCB ∘ (delT t j).val)))
  rw [trAlt_apply,Module.Basis.constr_basis]; simp [mul_assoc]
theorem trPull_wedge {k} (e : TrCV ≃ₗ[ℂ] TrCV) (z : TrCV) (a : CF k) : trPull e (k+1) (cwedge z a) = cwedge (trPull1 e z) (trPull e k a) := by
  funext t
  rw [trPull_apply,trAlt_wedge,AlternatingMap.alternatizeUncurryFin_apply]
  change _ = ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * trPull1 e z (t.val j) * trPull e k a (delT t j)
  apply Finset.sum_congr rfl; intro j _; rw [trPull_apply]
  change (-1:ℤ)^(j:ℕ) • ((trCB.constr ℂ z (e (trCB (t.val j)))) • (trAlt k a (fun r => e (trCB ((delT t j).val r))))) = _ * (trCB.constr ℂ z (e (trCB (t.val j)))) * _
  simp [mul_assoc]
end
end E7Su8InstantonComplex
