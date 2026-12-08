import Lemmas.HighestWeightFour
namespace E6InstantonComplex.HB.Four
noncomputable section
private def yy0 (i:X) : Fin 10 := if i.val<8 then 1 else 0
private lemma yy_eq (i:X) : yy (yy0 i)=y i := by unfold yy0 y; split <;> rfl
private abbrev basisH (i:X) : Head 4 := ⟨⟨triple i (yy0 i),wt3 ..,by simp⟩,rfl⟩
private lemma basis_eq (i:X) : zrow (basisH i).1.1 = vrow i := by
 funext c; change zrow (triple i (yy0 i)) c = _; rw [triplerow,yy_eq]; rfl
private lemma rzero : Rspace 4 true = ⊥ := by
 apply Submodule.finrank_eq_zero.mp
 let M : Matrix (Row 4 true) GradeIdealIndex ℂ := fun u b => (colZ b.1 b.2 u.val : ℂ)
 classical
 have H := Matrix.rank_transpose M; rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at H
 change rk (Rspace 4 true) = rk (Zspace 4 true) at H
 rw [tail_zero 4 true (Or.inr ⟨by decide,rfl⟩)] at H; simpa [rk] using H
lemma defect_four : rk (defect 4) = 16 := by
 classical
 let q := (Rspace 4 true).mkQ
 let vs (i:X) := q (vrow i)
 have hs : defect 4 = Submodule.span ℂ (Set.range vs) := by
   apply le_antisymm
   · apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩; change q (zrow u.1.1) ∈ Submodule.span ℂ (Set.range vs); rcases row_class u with h|⟨i,h|h⟩
     · simp [h]
     · rw [h]; exact Submodule.subset_span ⟨i,rfl⟩
     · rw [h,map_neg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i,rfl⟩)
   · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; change q (vrow i) ∈ defect 4; rw [←basis_eq]; exact Submodule.subset_span ⟨basisH i,rfl⟩
 have indep : LinearIndependent ℂ vrow := by
   apply Fintype.linearIndependent_iff.mpr; intro f h i
   have H := congrFun h (0,Sum.inr (x i)); simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,vrow,ite_true,piv,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,smul_eq_mul] at H
   simpa [mul_ite] using H
 have hq : q.ker = ⊥ := by rw [Submodule.ker_mkQ]; exact rzero
 rw [hs]; exact finrank_span_eq_card (indep.map' q hq)
theorem block_four : rk (highestBlock 4).range = 304 := by
 have b := block_bal 4; have d := defect_balance 4; rw [defect_four] at d
 change rk (highestBlock 4).range + rk (Zspace 4 false) = 320 + rk (Zspace 4 true) at b; omega
end
end E6InstantonComplex.HB.Four
