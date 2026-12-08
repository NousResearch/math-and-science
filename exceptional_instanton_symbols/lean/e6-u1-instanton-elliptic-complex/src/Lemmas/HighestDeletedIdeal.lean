import Lemmas.HighestIdealIntegral
import Lemmas.HighestDeletionCount
namespace E6InstantonComplex.HB
noncomputable section
abbrev mixcol (b : GradeIdealIndex) := pencilWedge 2 (highestMixedAxis b.1) (pencilReal (chartFrameForm b.2))
private lemma rcol (a: IX) (k:TFLabel) : pencilWedge 2 (pencilReal (eVec a)) (pencilReal (chartFrameForm k)) = pencilReal (gradeIdealColumn (a,k)) := by rw [pencilWedge_real]; rfl
private lemma mixed_span : highestIdealThree = Submodule.span ℂ (Set.range mixcol) := by
 let S : Submodule ℂ E := Submodule.span ℂ (Set.range mixcol)
 have real_mem (k : TFLabel) (a : IX) : pencilWedge 2 (pencilReal (eVec a)) (pencilReal (chartFrameForm k)) ∈ S := by
   induction a using (Fin.addCases (m:=27) (n:=27)) with
   | left i =>
     have hL : mixcol (i.castAdd 27,k) ∈ S := Submodule.subset_span ⟨_,rfl⟩
     have hR : mixcol (i.natAdd 27,k) ∈ S := Submodule.subset_span ⟨_,rfl⟩
     have H := S.smul_mem (1/2:ℂ) (S.add_mem hL hR)
     unfold mixcol highestMixedAxis at H; simp only [Fin.addCases_left,Fin.addCases_right] at H
     change _ • (pencilWedge 2 (_ + Complex.I • _) _ + pencilWedge 2 (_ - Complex.I • _) _) ∈ S at H
     simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at H
     convert H using 1 <;> module
   | right i =>
     have hL : mixcol (i.castAdd 27,k) ∈ S := Submodule.subset_span ⟨_,rfl⟩
     have hR : mixcol (i.natAdd 27,k) ∈ S := Submodule.subset_span ⟨_,rfl⟩
     have H := S.smul_mem (-Complex.I/2) (S.sub_mem hL hR)
     unfold mixcol highestMixedAxis at H; simp only [Fin.addCases_left,Fin.addCases_right] at H
     change _ • (pencilWedge 2 (_ + Complex.I • _) _ - pencilWedge 2 (_ - Complex.I • _) _) ∈ S at H
     simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,add_sub_sub_cancel,← two_smul ℂ,smul_smul] at H
     rw [show -Complex.I/2*(2*Complex.I)=1 by linear_combination -Complex.I_sq,one_smul] at H; exact H
 apply le_antisymm
 · rw [highestIdealColumns]; apply Submodule.span_le.mpr; rintro _ ⟨⟨a,k⟩,rfl⟩; change pencilReal (gradeIdealColumn (a,k)) ∈ S; rw [←rcol]; exact real_mem k a
 · have hr (a:IX) (k:TFLabel) : pencilWedge 2 (pencilReal (eVec a)) (pencilReal (chartFrameForm k)) ∈ highestIdealThree := by rw [rcol,highestIdealColumns]; exact Submodule.subset_span ⟨(a,k),rfl⟩
   apply Submodule.span_le.mpr; rintro _ ⟨⟨a,k⟩,rfl⟩; induction a using (Fin.addCases (m:=27) (n:=27)) with
   | left i =>
     unfold mixcol highestMixedAxis; simp only [Fin.addCases_left]; change pencilWedge 2 (_ + Complex.I • _) _ ∈ highestIdealThree
     rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply]; exact highestIdealThree.add_mem (hr _ _) (highestIdealThree.smul_mem _ (hr _ _))
   | right i =>
     unfold mixcol highestMixedAxis; simp only [Fin.addCases_right]; change pencilWedge 2 (_ - Complex.I • _) _ ∈ highestIdealThree
     rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]; exact highestIdealThree.sub_mem (hr _ _) (highestIdealThree.smul_mem _ (hr _ _))
def Zspace (j:Fin 7) (d:Bool) : Submodule ℂ (Row j d → ℂ) := Submodule.span ℂ (Set.range (fun b : GradeIdealIndex => fun r : Row j d => (colZ b.1 b.2 r.val : ℂ)))
lemma ideal_Z (j:Fin 7) (d:Bool) : ideal j d = Zspace j d := by
 rw [ideal,mixed_span,Submodule.map_span]; change Submodule.span ℂ _ = Submodule.span ℂ _
 apply le_antisymm
 · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
   have he : restrict j d (mixcol b) = (fac b.1 * ph b.2) • (fun r : Row j d => (colZ b.1 b.2 r.val : ℂ)) := funext (fun r => frame_col _ _ _)
   rw [he]; apply Submodule.smul_mem; exact Submodule.subset_span ⟨b,rfl⟩
 · apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩
   have he : restrict j d (mixcol b) = (fac b.1 * ph b.2) • (fun r : Row j d => (colZ b.1 b.2 r.val : ℂ)) := funext (fun r => frame_col _ _ _)
   have hn : fac b.1 * ph b.2 ≠ 0 := mul_ne_zero (fac_ne _) (by cases b.2 <;> simp [ph])
   apply (Submodule.smul_mem_iff _ hn).mp; rw [←he]; exact Submodule.subset_span ⟨_,⟨b,rfl⟩,rfl⟩
theorem of_integer_loss (h : ∑ j : Fin 7, rk (Zspace j false) = 79 + ∑ j : Fin 7, rk (Zspace j true)) : ∑ j : Fin 7, rk (highestBlock j).range = 1299 := of_loss (by simpa only [ideal_Z] using h)
end
end E6InstantonComplex.HB
