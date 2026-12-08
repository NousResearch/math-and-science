import Lemmas.SplitDefs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
namespace E7Spin12Sp1InstantonComplex
namespace AxisExterior
noncomputable section
abbrev CV := Fin 64 → ℂ
abbrev AltCF (k : ℕ) := CV [⋀^Fin k]→ₗ[ℂ] ℂ
abbrev cb := Pi.basisFun ℂ (Fin 64)
private def delT {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
private def tupleEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 64) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun t := ⟨t,t.strictMono⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def altIdx (k : ℕ) := (tupleEmb k).trans Set.powersetCard.ofFinEmbEquiv
def cfAlt (k : ℕ) : CF k ≃ₗ[ℂ] AltCF k := ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm).constr ℂ ≪≫ₗ exteriorPower.alternatingMapLinearEquiv.symm
theorem cfAlt_apply {k} (a : CF k) (t : IncTuple k) : cfAlt k a (cb ∘ t.val) = a t := by
  change ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm).constr ℂ a (exteriorPower.ιMulti ℂ k (cb ∘ t.val)) = a t
  convert Module.Basis.constr_basis ((Module.Basis.exteriorPower k cb).reindex (altIdx k).symm) ℂ a t using 2
  simp [Module.Basis.reindex_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,altIdx,tupleEmb]; rfl
theorem cfAlt_inv {k} (a : AltCF k) (t : IncTuple k) : (cfAlt k).symm a t = a (cb ∘ t.val) := by simpa using (cfAlt_apply ((cfAlt k).symm a) t).symm
abbrev cpull (e : CV ≃ₗ[ℂ] CV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := cfAlt k ≪≫ₗ AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm ≪≫ₗ (cfAlt k).symm
def cpull1 (e : CV ≃ₗ[ℂ] CV) : CV ≃ₗ[ℂ] CV := cb.constr ℂ ≪≫ₗ (e.symm.arrowCongr (LinearEquiv.refl ℂ ℂ)) ≪≫ₗ (cb.constr ℂ).symm
theorem cpull_apply {k} (e : CV ≃ₗ[ℂ] CV) (a : CF k) (t : IncTuple k) : cpull e k a t = cfAlt k a (fun j => e (cb (t.val j))) := cfAlt_inv _ _
theorem cfAlt_wedge {k} (z : CV) (a : CF k) : cfAlt (k+1) (cwedge z a) = AlternatingMap.alternatizeUncurryFin ((cb.constr ℂ z).smulRight (cfAlt k a)) := by
  apply (cfAlt (k+1)).symm.injective
  ext t
  rw [LinearEquiv.symm_apply_apply,cfAlt_inv,AlternatingMap.alternatizeUncurryFin_apply]
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * a (delT t j)) = _
  apply Finset.sum_congr rfl; intro j _
  change _ = _ • (((cb.constr ℂ z) (cb (t.val j))) • ((cfAlt k a) (cb ∘ (delT t j).val)))
  rw [cfAlt_apply,Module.Basis.constr_basis]; simp [mul_assoc]
theorem cpull_wedge {k} (e : CV ≃ₗ[ℂ] CV) (z : CV) (a : CF k) : cpull e (k+1) (cwedge z a) = cwedge (cpull1 e z) (cpull e k a) := by
  funext t
  rw [cpull_apply,cfAlt_wedge,AlternatingMap.alternatizeUncurryFin_apply]
  change _ = ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * cpull1 e z (t.val j) * cpull e k a (delT t j)
  apply Finset.sum_congr rfl; intro j _; rw [cpull_apply]
  change (-1:ℤ)^(j:ℕ) • ((cb.constr ℂ z (e (cb (t.val j)))) • (cfAlt k a (fun r => e (cb ((delT t j).val r))))) = _ * (cb.constr ℂ z (e (cb (t.val j)))) * _
  simp [mul_assoc]
theorem cpull_succ {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℂ (CF k)) : (csucc S).map (cpull e (k+1)).toLinearMap = csucc (S.map (cpull e k).toLinearMap) := by
  unfold csucc; rw [Submodule.map_iSup]
  have he (z : CV) : (S.map (cwedge z)).map (cpull e (k+1)).toLinearMap = (S.map (cpull e k).toLinearMap).map (cwedge (cpull1 e z)) := by
    ext y; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,(cpull_wedge e z a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,cpull_wedge e z a⟩
  simp_rw [he]
  apply le_antisymm
  · apply iSup_le; intro z; exact le_iSup (fun u : CV => (S.map (cpull e k).toLinearMap).map (cwedge u)) (cpull1 e z)
  · apply iSup_le; intro z; obtain ⟨u,rfl⟩ := (cpull1 e).surjective z; exact le_iSup (fun u : CV => (S.map (cpull e k).toLinearMap).map (cwedge (cpull1 e u))) u
theorem cpull_rank {k} (e : CV ≃ₗ[ℂ] CV) (S : Submodule ℂ (CF (k+1))) (z : CV) : cRank S z = cRank (S.map (cpull e (k+1)).toLinearMap) (cpull1 e z) := by
  let a := cpull e k; let b := cpull e (k+1)
  have he : (S.comap (cwedge z)).map a.toLinearMap = (S.map b.toLinearMap).comap (cwedge (cpull1 e z)) := by
    ext x; obtain ⟨y,rfl⟩ := a.surjective x
    change (a y ∈ (S.comap (cwedge z)).map a.toLinearMap) ↔ cwedge (cpull1 e z) (a y) ∈ S.map b.toLinearMap
    rw [←cpull_wedge]; constructor
    · rintro ⟨v,hv,h⟩; have h' : v = y := a.injective h; subst v; exact ⟨_,hv,rfl⟩
    · rintro ⟨v,hv,h⟩; have h' : v = cwedge z y := b.injective h; subst v; exact ⟨y,hv,rfl⟩
  have h := (Submodule.equivMapOfInjective a.toLinearMap a.injective (S.comap (cwedge z))).finrank_eq
  rw [he] at h
  have h1 := (S.mkQ.comp (cwedge z)).finrank_range_add_finrank_ker
  have h2 := ((S.map b.toLinearMap).mkQ.comp (cwedge (cpull1 e z))).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1 h2
  change Module.finrank ℂ (S.mkQ.comp (cwedge z)).range = Module.finrank ℂ ((S.map b.toLinearMap).mkQ.comp (cwedge (cpull1 e z))).range; omega
end
end AxisExterior
end E7Spin12Sp1InstantonComplex
