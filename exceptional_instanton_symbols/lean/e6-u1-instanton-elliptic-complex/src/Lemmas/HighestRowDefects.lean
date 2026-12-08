import Lemmas.HighestHeadRanks
namespace E6InstantonComplex.HB
noncomputable section
abbrev RowVec := GradeIdealIndex → ℂ
def zrow (u:Tr) : RowVec := fun b => (colZ b.1 b.2 u : ℂ)
def Rspace (j:Fin 7) (d:Bool) := Submodule.span ℂ (Set.range (fun u:Row j d => zrow u.val))
def defect (j:Fin 7) := Submodule.span ℂ (Set.range (fun u:Head j => (Rspace j true).mkQ (zrow u.1.1)))
private lemma transpose_rank (j:Fin 7) (d:Bool) : rk (Rspace j d) = rk (Zspace j d) := by
 classical
 let M : Matrix (Row j d) GradeIdealIndex ℂ := fun u b => (colZ b.1 b.2 u.val : ℂ)
 have h := Matrix.rank_transpose M; rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at h; exact h
private lemma del_le (j:Fin 7) : Rspace j true ≤ Rspace j false := by
 apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩; exact Submodule.subset_span ⟨⟨u.1,u.2.1,by simp⟩,rfl⟩
private lemma delete_map (j:Fin 7) : (Rspace j false).map (Rspace j true).mkQ = defect j := by
 change (Submodule.span ℂ (Set.range (fun u:Row j false => zrow u.val))).map (Rspace j true).mkQ = _
 rw [Submodule.map_span]; apply le_antisymm
 · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨u,rfl⟩,rfl⟩; by_cases h : u.1.1 0=0
   · exact Submodule.subset_span ⟨⟨u,h⟩,rfl⟩
   · have hm : zrow u.1 ∈ Rspace j true := Submodule.subset_span ⟨⟨u.1,u.2.1,fun _ => h⟩,rfl⟩
     change (Rspace j true).mkQ (zrow u.1) ∈ defect j; simp [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hm]
 · apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩; exact Submodule.subset_span ⟨_,⟨u.1,rfl⟩,rfl⟩
lemma defect_balance (j:Fin 7) : rk (defect j) + rk (Zspace j true) = rk (Zspace j false) := by
 let D := Rspace j true; let A := Rspace j false
 let f := D.mkQ.comp A.subtype
 have H := f.finrank_range_add_finrank_ker
 have hr : f.range = defect j := by rw [LinearMap.range_comp,Submodule.range_subtype]; exact delete_map j
 have hk : f.ker = D.comap A.subtype := by rw [LinearMap.ker_comp,Submodule.ker_mkQ]
 rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (del_le j)).finrank_eq] at H
 rw [←transpose_rank,←transpose_rank]; exact H
def expected (j:Fin 7) : ℕ := ![0,0,16,47,16,0,0] j
lemma defect_tail (j:Fin 7) (h:5 ≤ j.val) : rk (defect j) = 0 := by
 have q := defect_balance j; rw [tail_zero j true (.inl h),tail_zero j false (.inl h)] at q; simpa [rk] using q
theorem of_defects (h : ∀ j : Fin 7, j.val < 5 → rk (defect j) = expected j) : ∑ j : Fin 7, rk (highestBlock j).range = 1299 := by
 apply of_integer_loss
 have q (j:Fin 7) : rk (Zspace j false) = expected j + rk (Zspace j true) := by
   rw [←defect_balance]; by_cases hj : j.val<5
   · rw [h j hj]
   · have hh : ∀ k:Fin 7, ¬ k.val<5 → expected k=0 := by decide
     rw [defect_tail j (by omega),hh j hj]
 calc
   _ = ∑ j : Fin 7, (expected j + rk (Zspace j true)) := Finset.sum_congr rfl fun j _ => q j
   _ = _ := by rw [Finset.sum_add_distrib]; congr 1
end
end E6InstantonComplex.HB
