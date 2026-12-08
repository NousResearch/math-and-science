import Lemmas.CIIActionImage
namespace CartanClassicalInstantonSymbols
noncomputable def ciiMinor {ι : Type*} {k : ℕ} (a : Fin k → ι) : Alt ι k := Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℝ ℝ a)
theorem ciiMinor_apply {ι : Type*} {k : ℕ} (a : Fin k → ι) (v : Fin k → ι → ℝ) : ciiMinor a v = (Matrix.of fun i j => v i (a j)).det := rfl
lemma ciiMinor_wedge {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (x : ι) (a : Fin k → ι) : wedge1 (Pi.single x 1) (ciiMinor a) = ciiMinor (Fin.cons x a) := by
  ext v
  rw [wedge_insert_apply,ciiMinor_apply,Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl; intro j _
  simp [ciiMinor_apply,Function.comp_def,Matrix.submatrix,Matrix.of_apply]
theorem cii_collapse_span {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α] (e : α ≃ ι) {k : ℕ} (S : Submodule ℝ (Alt ι k)) (h : ∀ a : Fin k ↪o α, ciiMinor (e ∘ a) ∈ S) : S = ⊤ := by
  classical
  let b := (Pi.basisFun ℝ ι).reindex e.symm
  let B := (Module.Basis.exteriorPower k b).dualBasis.map (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := ι → ℝ) (N := ℝ) (n := k)).symm
  refine top_unique (B.span_eq ▸ Submodule.span_le.mpr ?_)
  rintro w ⟨s,rfl⟩
  have he : B s = ciiMinor (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    ext v
    simp [B,Module.Basis.map_apply,exteriorPower.alternatingMapLinearEquiv_symm_apply,exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,ciiMinor_apply,b,Module.Basis.coord_apply,Module.Basis.reindex,Function.comp_def]
  rw [he]; exact h _
end CartanClassicalInstantonSymbols
