import Lemmas.SplitModel
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
namespace E8E7Sp1InstantonComplex.Transport
noncomputable section
abbrev Alt (k : ℕ) := CV [⋀^Fin k]→ₗ[ℂ] ℂ
abbrev cb := Pi.basisFun ℂ (Fin 112)
private def delT {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
private def tupleEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 112) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun t := ⟨t,t.strictMono⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def altIdx (k : ℕ) := (tupleEmb k).trans Set.powersetCard.ofFinEmbEquiv
def alt (k : ℕ) : CF k ≃ₗ[ℂ] Alt k := ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm).constr ℂ ≪≫ₗ exteriorPower.alternatingMapLinearEquiv.symm
theorem alt_apply {k} (a : CF k) (t : IncTuple k) : alt k a (cb ∘ t.val) = a t := by
  change ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm).constr ℂ a (exteriorPower.ιMulti ℂ k (cb ∘ t.val)) = a t
  convert Module.Basis.constr_basis ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm) ℂ a t using 2
  simp [Module.Basis.reindex_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,altIdx,tupleEmb]; rfl
theorem alt_inv {k} (a : Alt k) (t : IncTuple k) : (alt k).symm a t = a (cb ∘ t.val) := by simpa using (alt_apply ((alt k).symm a) t).symm
abbrev pull (e : CV ≃ₗ[ℂ] CV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := alt k ≪≫ₗ AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm ≪≫ₗ (alt k).symm
def pull1 (e : CV ≃ₗ[ℂ] CV) : CV ≃ₗ[ℂ] CV := cb.constr ℂ ≪≫ₗ (e.symm.arrowCongr (LinearEquiv.refl ℂ ℂ)) ≪≫ₗ (cb.constr ℂ).symm
theorem pull_apply {k} (e : CV ≃ₗ[ℂ] CV) (a : CF k) (t : IncTuple k) : pull e k a t = alt k a (fun j => e (cb (t.val j))) := alt_inv _ _
theorem alt_wedge {k} (z : CV) (a : CF k) : alt (k+1) (cwedge k z a) = AlternatingMap.alternatizeUncurryFin ((cb.constr ℂ z).smulRight (alt k a)) := by
  apply (alt (k+1)).symm.injective
  ext t
  rw [LinearEquiv.symm_apply_apply,alt_inv,AlternatingMap.alternatizeUncurryFin_apply]
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * a (delT t j)) = _
  apply Finset.sum_congr rfl; intro j _
  change _ = _ • (((cb.constr ℂ z) (cb (t.val j))) • ((alt k a) (cb ∘ (delT t j).val)))
  rw [alt_apply,Module.Basis.constr_basis]; simp [mul_assoc]
theorem pull_wedge {k} (e : CV ≃ₗ[ℂ] CV) (z : CV) (a : CF k) : pull e (k+1) (cwedge k z a) = cwedge k (pull1 e z) (pull e k a) := by
  funext t
  rw [pull_apply,alt_wedge,AlternatingMap.alternatizeUncurryFin_apply]
  change _ = ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * pull1 e z (t.val j) * pull e k a (delT t j)
  apply Finset.sum_congr rfl; intro j _; rw [pull_apply]
  change (-1:ℤ)^(j:ℕ) • ((cb.constr ℂ z (e (cb (t.val j)))) • (alt k a (fun r => e (cb ((delT t j).val r))))) = _ * (cb.constr ℂ z (e (cb (t.val j)))) * _
  simp [mul_assoc]
end
end E8E7Sp1InstantonComplex.Transport
