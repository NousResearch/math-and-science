import Lemmas.HighestRawDiag
namespace E6InstantonComplex.HB
noncomputable section
abbrev E := PencilC (Form 3)
abbrev Row (j:Fin 7) (del:Bool) := {u:Tr // wt u = (j.val:ℤ)-1 ∧ (del = true → u.1 0 ≠ 0)}
def restrict (j:Fin 7) (del:Bool) : E →ₗ[ℂ] (Row j del → ℂ) := (LinearMap.funLeft ℂ ℂ Subtype.val).comp (coords 3).toLinearMap
lemma restrict_surj (j:Fin 7) (del:Bool) : Function.Surjective (restrict j del) := by
 classical
 intro y; refine ⟨(coords 3).symm (fun u => if h : _ then y ⟨u,h⟩ else 0),?_⟩
 funext u; change coords 3 ((coords 3).symm _) u.val = _; rw [LinearEquiv.apply_symm_apply,dif_pos u.property]
private lemma ker_le (j : Fin 7) (d : Bool) (S : Submodule ℂ E) (H : ∀ u : Tr, ¬(wt u = (j.val:ℤ)-1 ∧ (d=true → u.1 0 ≠ 0)) → raw (u.1 0) (drop u 0) ∈ S) : (restrict j d).ker ≤ S := by
 classical
 intro x hx
 let B (u:Tr) := (((coords 3 x u) / scale3 u) : ℂ) • raw (u.1 0) (drop u 0)
 have rep : ∑ u, B u = x := by
   apply (coords 3).injective; funext v; rw [map_sum,Finset.sum_apply,Finset.sum_eq_single v]
   · change coords 3 (_ • _) v = _; rw [map_smul,Pi.smul_apply,smul_eq_mul,raw_diag,if_pos rfl]; exact div_mul_cancel₀ _ (scale3_ne _)
   · intro u _ hu; change coords 3 (_ • _) v = 0; simp only [map_smul,Pi.smul_apply,smul_eq_mul,raw_diag,if_neg (Ne.symm hu),mul_zero]
   · simp
 rw [← rep]; apply S.sum_mem; intro u _; by_cases h : wt u = (j.val:ℤ)-1 ∧ (d=true → u.1 0 ≠ 0)
 · have hz := congrFun (LinearMap.mem_ker.mp hx) (⟨u,h⟩ : Row j d); change coords 3 x u = 0 at hz; simp [B,hz]
 · exact S.smul_mem _ (H u h)
lemma off_le (j:Fin 7) (d:Bool) : rawGradeOff j ≤ (restrict j d).ker := by
 apply Submodule.span_le.mpr; rintro _ ⟨a,t,h,rfl⟩; apply LinearMap.mem_ker.mpr; funext u; exact raw_away _ _ _ (by rw [u.property.1]; exact Ne.symm h)
private lemma off_contains (j : Fin 7) (u : Tr) (h : wt u ≠ (j.val:ℤ)-1) : raw (u.1 0) (drop u 0) ∈ rawGradeOff j := Submodule.subset_span ⟨u.1 0,drop u 0,h,rfl⟩
lemma ker_full (j:Fin 7) : (restrict j false).ker = rawGradeOff j := le_antisymm (ker_le j false _ (by intro u h; exact off_contains j u (by simpa using h))) (off_le j false)
private lemma col_mem (j:Fin 7) (u:Tr) (hw : wt u = (j.val:ℤ)-1) (hz : u.1 0 = 0) : raw (u.1 0) (drop u 0) ∈ (gradeRawColumns j).range := by
 classical
 have h0 := (highestWeight_top 0).2 rfl
 have ht : highestWeight ((drop u 0).1 0) + highestWeight ((drop u 0).1 1) = (j.val:ℤ)-3 := by rw [weight_drop u 0,hz,h0] at hw; omega
 let t : GradePair j := ⟨drop u 0,ht⟩
 let c := (Real.sqrt 2 : ℂ)/2
 have hc : c ≠ 0 := by norm_num [c]
 have hm : pencilWedge 2 pencilAlpha (gradeRawPair t.val) ∈ (gradeRawColumns j).range := by unfold gradeRawColumns; rw [Fintype.range_linearCombination]; exact Submodule.subset_span ⟨t,rfl⟩
 rw [highestMixedZero,map_smul,LinearMap.smul_apply] at hm
 rw [hz]; exact ((gradeRawColumns j).range.smul_mem_iff hc).mp hm
private lemma cols_le (j:Fin 7) : (gradeRawColumns j).range ≤ (restrict j true).ker := by
 classical
 unfold gradeRawColumns; rw [Fintype.range_linearCombination]; apply Submodule.span_le.mpr; rintro _ ⟨t,rfl⟩; change pencilWedge 2 pencilAlpha (gradeRawPair t.val) ∈ _; rw [highestMixedZero,map_smul,LinearMap.smul_apply]; apply Submodule.smul_mem
 apply LinearMap.mem_ker.mpr; funext u; change coords 3 (raw 0 t.val) u.val = 0; rw [wedge_ax]; apply Finset.sum_eq_zero; intro i _
 have hn := u.property.2 rfl; have hm := u.val.2.monotone (Fin.zero_le i); have hi : u.val.1 i ≠ 0 := by intro e; rw [e] at hm; exact hn (le_antisymm hm (Fin.zero_le _))
 rw [if_neg hi,mul_zero,zero_mul]
theorem ker_delete (j:Fin 7) : (restrict j true).ker = rawGradeOff j ⊔ (gradeRawColumns j).range := by
 apply le_antisymm _ (sup_le (off_le j true) (cols_le j)); apply ker_le; intro u hu; by_cases hw : wt u = (j.val:ℤ)-1
 · have hz : u.1 0 = 0 := by simpa [hw] using hu
   exact Submodule.mem_sup_right (col_mem j u hw hz)
 · exact Submodule.mem_sup_left (off_contains j u hw)
end
end E6InstantonComplex.HB
