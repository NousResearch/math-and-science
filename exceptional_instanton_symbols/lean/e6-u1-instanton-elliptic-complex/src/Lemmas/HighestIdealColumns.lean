import Lemmas.HighestRawRankBalance
import Lemmas.ChartFrameAction
namespace E6InstantonComplex
noncomputable section
abbrev GradeIdealIndex := Fin 54 × TFLabel
def gradeIdealColumn (b : GradeIdealIndex) : Form 3 := wedge1 (eVec b.1) (chartFrameForm b.2)
private lemma gradeIdealReal : W3 = Submodule.span ℝ (Set.range gradeIdealColumn) := by
  let S := Submodule.span ℝ (Set.range gradeIdealColumn)
  have axis (i : Fin 54) : e6u1Subspace ≤ S.comap (wedge1 (eVec i)) := by
    rw [chartFrame_span]; apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span (show wedge1 (eVec i) (chartFrameForm k) ∈ Set.range gradeIdealColumn from ⟨(i,k),rfl⟩)
  apply le_antisymm
  · change cubicIdeal e6u1Subspace ≤ S
    rw [← cubicSynthesis_range]; rintro _ ⟨w,rfl⟩
    unfold cubicSynthesis; rw [LinearMap.sum_apply]; apply S.sum_mem; intro i _; exact axis i (w i).property
  · apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩; exact Submodule.subset_span ⟨_,_,(tfPrimal b.2).property,rfl⟩
/-- The entire complexified cubic ideal is spanned by 54 × 79 explicit frozen columns. -/
theorem highestIdealColumns : highestIdealThree = Submodule.span ℂ (Set.range (fun b : GradeIdealIndex => pencilReal (gradeIdealColumn b))) := by
  change W3.baseChange ℂ = _
  rw [gradeIdealReal,Submodule.baseChange_span]
  congr 1; ext z; constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
end
end E6InstantonComplex
