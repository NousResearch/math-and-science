import Lemmas.SplitModel
namespace E8So16InstantonComplex
noncomputable section
abbrev CAlt (k : ℕ) := CV [⋀^Fin k]→ₗ[ℂ] ℂ
private def embTuple (k : ℕ) : (Fin k ↪o Fin 128) ≃ IncTuple k where
  toFun e := ⟨e,e.strictMono⟩
  invFun t := OrderEmbedding.ofStrictMono t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl
private def cb (k : ℕ) := ((Pi.basisFun ℂ (Fin 128)).exteriorPower k).reindex (Set.powersetCard.ofFinEmbEquiv.symm.trans (embTuple k))
private lemma cb_apply (k : ℕ) (t : IncTuple k) : cb k t = exteriorPower.ιMulti ℂ k ((Pi.basisFun ℂ (Fin 128)) ∘ t.val) := by
  unfold cb; rw [Module.Basis.reindex_apply]; simp [Module.Basis.exteriorPower,exteriorPower.ιMulti_family,embTuple]; rfl
def altCoords (k : ℕ) : CAlt k ≃ₗ[ℂ] CF k := exteriorPower.alternatingMapLinearEquiv.trans ((cb k).constr ℂ).symm
lemma altCoords_eval (k : ℕ) (f : CAlt k) (t : IncTuple k) : altCoords k f t = f ((Pi.basisFun ℂ (Fin 128)) ∘ t.val) := by
  let e := (cb k).constr (M':=ℂ) ℂ
  let L := exteriorPower.alternatingMapLinearEquiv f
  have h := (cb k).constr_basis ℂ (e.symm L) t
  change (e.symm L) t = _
  change e (e.symm L) (cb k t) = _ at h
  rw [e.apply_symm_apply,cb_apply] at h
  exact h.symm.trans (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f _)
def altWedge {k : ℕ} (p : CV →ₗ[ℂ] ℂ) (f : CAlt k) : CAlt (k+1) := AlternatingMap.alternatizeUncurryFin (p.smulRight f)
theorem altCoords_wedge (k : ℕ) (p : CV →ₗ[ℂ] ℂ) (f : CAlt k) : altCoords (k+1) (altWedge p f) = cwedge k (fun i => p ((Pi.basisFun ℂ (Fin 128)) i)) (altCoords k f) := by
  ext t
  rw [altCoords_eval,altWedge,AlternatingMap.alternatizeUncurryFin_apply]
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro j _
  rw [altCoords_eval]
  simp [LinearMap.smulRight_apply, smul_eq_mul, mul_assoc, Function.comp_def]
  exact Or.inl rfl
end
end E8So16InstantonComplex
