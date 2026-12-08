import Lemmas.FiniteSplitColumns
import Lemmas.TupleDimensions
namespace Spin10InstantonComplex
noncomputable section
abbrev EAlt (k : ℕ) := CV [⋀^Fin k]→ₗ[ℂ] ℂ
def tupleSet (k : ℕ) := (tupleOrderEquiv k).trans Set.powersetCard.ofFinEmbEquiv
def tupleExtBasis (k : ℕ) : Module.Basis (IncTuple k) ℂ (⋀[ℂ]^k CV) := ((Pi.basisFun ℂ (Fin 32)).exteriorPower k).reindex (tupleSet k).symm
def tupleAlt (k : ℕ) : CF k ≃ₗ[ℂ] EAlt k := ((tupleExtBasis k).constr ℂ).trans exteriorPower.alternatingMapLinearEquiv.symm
theorem tupleAlt_eval (k : ℕ) (w : CF k) (t : IncTuple k) : tupleAlt k w (fun j => axis (t.val j)) = w t := by
  change (exteriorPower.alternatingMapLinearEquiv.symm (((tupleExtBasis k).constr ℂ) w)) _ = _
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply,LinearMap.compAlternatingMap_apply]
  have he : exteriorPower.ιMulti ℂ k (fun j => axis (t.val j)) = tupleExtBasis k t := by
    rw [tupleExtBasis,Module.Basis.reindex_apply,exteriorPower.basis_apply]; simp only [Equiv.symm_symm]
    unfold exteriorPower.ιMulti_family
    congr 1; funext j
    simp [tupleSet,tupleOrderEquiv,axis]; rfl
  rw [he,Module.Basis.constr_basis]
theorem alt_ext_tuple {k} {f g : EAlt k} (h : ∀ t : IncTuple k, f (fun j => axis (t.val j)) = g (fun j => axis (t.val j))) : f = g := by
  apply (tupleAlt k).symm.injective
  funext t
  simpa only [← tupleAlt_eval k,LinearEquiv.apply_symm_apply] using h t

def evalCov (z : CV) : CV →ₗ[ℂ] ℂ := (Pi.basisFun ℂ (Fin 32)).constr ℂ z
theorem evalCov_axis (z : CV) (i : Fin 32) : evalCov z (axis i) = z i := by simpa [evalCov,axis] using (Pi.basisFun ℂ (Fin 32)).constr_basis ℂ z i
def altWedge {k} (z : CV) (w : EAlt k) : EAlt (k+1) := AlternatingMap.alternatizeUncurryFin ((evalCov z).smulRight w)
theorem tupleAlt_wedge (k : ℕ) (z : CV) (w : CF k) : tupleAlt (k+1) (cwedge k z w) = altWedge z (tupleAlt k w) := by
  apply alt_ext_tuple; intro t
  rw [tupleAlt_eval,altWedge,AlternatingMap.alternatizeUncurryFin_apply]
  change ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * z (t.val j) * w ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩ = _
  apply Finset.sum_congr rfl; intro j _
  let t' : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
  have he := tupleAlt_eval k w t'
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,LinearMap.smulRight_apply,smul_apply,smul_eq_mul,evalCov_axis]
  change _ = (-1:ℂ)^(j:ℕ) * (z (t.val j) * tupleAlt k w (fun i => axis (t'.val i)))
  rw [he,mul_assoc]

def covPull (g : CV ≃ₗ[ℂ] CV) (z : CV) : CV := fun i => evalCov z (g (axis i))
def altPull (g : CV ≃ₗ[ℂ] CV) (k : ℕ) : EAlt k ≃ₗ[ℂ] EAlt k where
  toFun w := w.compLinearMap g.toLinearMap
  invFun w := w.compLinearMap g.symm.toLinearMap
  left_inv f := by apply AlternatingMap.ext; intro v; change f (fun i => g (g.symm (v i))) = _; simp
  right_inv f := by apply AlternatingMap.ext; intro v; change f (fun i => g.symm (g (v i))) = _; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def tuplePull (g : CV ≃ₗ[ℂ] CV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := ((tupleAlt k).trans (altPull g k)).trans (tupleAlt k).symm
theorem evalCov_pull (g : CV ≃ₗ[ℂ] CV) (z v : CV) : evalCov (covPull g z) v = evalCov z (g v) := by
  have h : evalCov (covPull g z) = (evalCov z).comp g.toLinearMap := by
    apply (Pi.basisFun ℂ (Fin 32)).ext; intro i
    rw [Pi.basisFun_apply]; change evalCov _ (axis i) = _; rw [evalCov_axis]; rfl
  exact LinearMap.congr_fun h v
theorem tuplePull_cwedge (g : CV ≃ₗ[ℂ] CV) (k : ℕ) (z : CV) (w : CF k) : tuplePull g (k+1) (cwedge k z w) = cwedge k (covPull g z) (tuplePull g k w) := by
  apply (tupleAlt (k+1)).injective
  simp only [tuplePull,LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,tupleAlt_wedge]
  apply AlternatingMap.ext; intro v
  change altWedge z _ (fun j => g (v j)) = altWedge (covPull g z) _ v
  simp only [altWedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply,smul_apply,evalCov_pull]
  rfl
end
end Spin10InstantonComplex
