import Lemmas.ChartElementaryOfIdeal
import Lemmas.TraceFrame
import Lemmas.DerivReconstruct
namespace E6InstantonComplex
noncomputable section
abbrev chartFrameForm (k : TFLabel) : Form 2 := (tfPrimal k).val
lemma chartFrame_span : e6u1Subspace = Submodule.span ℝ (Set.range chartFrameForm) := by
  let P := Submodule.span ℝ (Set.range chartFrameForm)
  have gen (k : TFLabel) : chartFrameForm k ∈ P := Submodule.subset_span ⟨k,rfl⟩
  have hmD (i) : derivGen (derivPick i) ∈ P := (P.smul_mem_iff (div_ne_zero (by norm_num : (4:ℝ) ≠ 0) (dPairScale_ne _))).mp (gen (.inl i))
  have hmJ (i) : jordanMap (rawDUnit i) ∈ P := (P.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp (gen (.inr i))
  have hD : derivBlock ≤ P := by
    rw [deriv_finite_span]; apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩; change derivGen p ∈ P
    rw [derivReconstruct p]; exact P.sum_mem fun i _ => P.smul_mem _ (hmD i)
  have hJ (u : AC) : jordanMap u ∈ P := by
    obtain ⟨c,hc⟩ := singletons_spanA u; rw [hc,map_sum]
    apply P.sum_mem; intro i _; rw [map_smul,basisA_scaled,map_smul]; exact P.smul_mem _ (P.smul_mem _ (hmJ i))
  apply le_antisymm _ (Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact (tfPrimal k).property))
  apply sup_le _ (Submodule.span_le.mpr (by rintro _ ⟨rfl⟩; exact hJ (unpackA albertOne)))
  apply Submodule.span_le.mpr; rintro _ (⟨a,b,rfl⟩ | ⟨a,_,rfl⟩)
  · exact hD (Submodule.subset_span ⟨a,b,rfl⟩)
  · exact hJ (unpackA a)
set_option maxRecDepth 8000 in
theorem chartElementary_of_frame (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k : TFLabel, chartExteriorPull (chartBlockChange (chartNormalized j hj)) 2 (pencilReal (chartFrameForm k)) ∈ e6u1Subspace.baseChange ℂ) : HasElementaryPencilAction j := by
  apply chartElementary_of_ideal j hj
  change e6u1Subspace.baseChange ℂ ≤ (e6u1Subspace.baseChange ℂ).comap _
  conv_lhs => rw [chartFrame_span,Submodule.baseChange_span]
  apply Submodule.span_le.mpr; rintro _ ⟨_,⟨k,rfl⟩,rfl⟩; exact h k
end
end E6InstantonComplex
