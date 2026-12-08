import Lemmas.CIICollapseSpan
namespace CartanClassicalInstantonSymbols
lemma cii_collapse_delta {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α] [DecidableEq ι] (e : α ≃ ι) {k : ℕ} (S : Submodule ℝ (Alt ι k)) (h : ∀ a : Fin k ↪o α, ∃ w ∈ S, ∀ j : Fin k ↪o α, w (fun l => Pi.single (e (j l)) 1) = if j = a then 1 else 0) : S = ⊤ := by
  classical
  let b := (Pi.basisFun ℝ ι).reindex e.symm
  let E := exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := ι → ℝ) (N := ℝ) (n := k)
  let D := Module.Basis.exteriorPower k b
  let B := D.dualBasis.map E.symm
  refine top_unique (B.span_eq ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨s,rfl⟩
  obtain ⟨w, hw, he⟩ := h (Set.powersetCard.ofFinEmbEquiv.symm s)
  have eq : w = B s := by
    apply E.injective
    apply D.ext
    intro t
    change E w (D t) = E (E.symm (D.dualBasis s)) (D t)
    rw [E.apply_symm_apply,Module.Basis.dualBasis_apply_self]
    rw [show D t = exteriorPower.ιMulti_family ℝ k b t from exteriorPower.basis_apply ..]
    change exteriorPower.alternatingMapLinearEquiv w ((exteriorPower.ιMulti ℝ k) _) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simpa [b,Function.comp_def] using he (Set.powersetCard.ofFinEmbEquiv.symm t)
  rwa [← eq]
end CartanClassicalInstantonSymbols
