import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
noncomputable section
private def AxisPiece {k : ℕ} (w : ℤ) : CF k →ₗ[ℂ] CF k where
  toFun a t := if (∑ j,wt (t.val j))=w then a t else 0
  map_add' a b := by ext t; by_cases h : (∑ j,wt (t.val j))=w <;> simp [h]
  map_smul' c a := by ext t; by_cases h : (∑ j,wt (t.val j))=w <;> simp [h]
private theorem AxisPieceSingle {k : ℕ} (a : CF k) (w : ℤ) (i : Fin 70) : AxisPiece w (cwedge (Pi.single i (1:ℂ)) a) = cwedge (Pi.single i (1:ℂ)) (AxisPiece (w-wt i) a) := by
  ext t
  simp only [AxisPiece,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  conv_lhs => arg 3; rw [← Finset.sum_const_zero (s:=Finset.univ (α:=Fin (k+1))) (M:=ℂ)]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl; intro j _
  have he := Fin.sum_univ_succAbove (fun l => wt (t.val l)) j
  by_cases h : t.val j = i
  · have hh : (∑ j,wt (t.val j))=w ↔ (∑ l,wt ((t.val ∘ j.succAbove) l))=w-wt i := by simp only [Function.comp_apply]; rw [h] at he; omega
    simp only [hh,mul_ite,mul_zero]
  · simp [Pi.single_eq_of_ne h]
private theorem AxisExpand {k : ℕ} (x : Fin 70 → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j hj
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
private theorem AxisGradedSucc {k : ℕ} (S : Submodule ℂ (CF k)) (hg : Graded S) : Graded (csucc S) := by
  intro a ha w
  change AxisPiece w a ∈ csucc S
  suffices hh : csucc S ≤ (csucc S).comap (AxisPiece w) from hh ha
  apply iSup_le; intro x
  rintro _ ⟨v,hv,rfl⟩
  change AxisPiece w (cwedge x v) ∈ csucc S
  rw [AxisExpand,map_sum]
  apply Submodule.sum_mem; intro i hi
  rw [map_smul,AxisPieceSingle]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (Pi.single i (1:ℂ)) (Submodule.mem_map_of_mem (hg v hv _)))
private theorem AxisGenPiece (g : Fin 63) (w d : ℤ) (H : ∀ i j, splitEntry g i j = 0 ∨ wt i + wt j = d) : AxisPiece w (splitForm g) ∈ C2a := by
  have heq : AxisPiece w (splitForm g) = if d = w then splitForm g else 0 := by
    funext t
    rcases H (t.val 0) (t.val 1) with h|h <;> by_cases hw : d = w <;> simp [AxisPiece, Fin.sum_univ_two, hw, splitForm, h]
  rw [heq]; split_ifs
  · exact Submodule.subset_span ⟨g,rfl⟩
  · exact C2a.zero_mem
theorem AxisGradedExterior (h : ∀ g, ∃ d : ℤ, ∀ i j, splitEntry g i j = 0 ∨ wt i + wt j = d) : Graded C2a ∧ Graded C3a ∧ Graded C4a := by
  have g : Graded C2a := by
    intro a ha w
    suffices h' : C2a ≤ C2a.comap (AxisPiece w) from h' ha
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩; obtain ⟨d,hd⟩ := h j; exact AxisGenPiece j w d hd
  exact ⟨g,AxisGradedSucc C2a g,AxisGradedSucc C3a (AxisGradedSucc C2a g)⟩
end
end E7Su8InstantonComplex
