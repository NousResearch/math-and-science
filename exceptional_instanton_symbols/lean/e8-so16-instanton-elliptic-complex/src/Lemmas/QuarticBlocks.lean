import Lemmas.QuarticEntry
open private wt target_of_ne hits_all mask_bounded hits from Lemmas.TwoSupport
namespace E8So16InstantonComplex
noncomputable section
def quarticRelMass (g : Fin 120) : Weight 2 := wt g
private lemma qhom (g : Fin 120) (t : IncTuple 2) (hg : splitForm g t ≠ 0) : ∀ i, mass t i = (quarticRelMass g i).val := by
  have hn : splitOp g (splitMask (t.1 0) ^^^ 255) (splitMask (t.1 1)) ≠ 0 := by intro h; exact hg (by simp [splitForm,h])
  have h := hits_all g ⟨_, mask_bounded (t.1 1)⟩
  simpa only [hits,target_of_ne hn,Nat.xor_xor_cancel_right,mass,Fin.sum_univ_two,quarticRelMass] using h
abbrev QuarticPair := {p : Fin 128 × Fin 128 // p.1 < p.2}
abbrev QuarticColumn := QuarticPair × Fin 120
def qbit (a : Fin 128) (i : Fin 8) := (splitMask a >>> i.val) % 2
def quarticColWeight (c : QuarticColumn) : Weight 4 := fun i => ⟨qbit c.1.val.1 i + qbit c.1.val.2 i + (quarticRelMass c.2 i).val, by have := (quarticRelMass c.2 i).isLt; unfold qbit; omega⟩
def quarticInclude (c : QuarticColumn) : Col 2 := (c.1.val.1,c.1.val.2,c.2)
private lemma mass_step {k} (a : Fin 128) (u : CF k) (t : IncTuple (k+1)) (h : cwedge k (axis a) u t ≠ 0) (v : Fin 8 → ℕ) (hu : ∀ s, u s ≠ 0 → ∀ i, mass s i = v i) : ∀ i, mass t i = qbit a i + v i := by
  classical
  change (∑ j : Fin (k+1), (-1:ℂ)^j.val * axis a (t.val j) * u ⟨t.val ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩) ≠ 0 at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha : t.val j = a := by by_contra hn; exact hj (by simp [axis,Pi.single_eq_of_ne hn])
  have hv := (mul_ne_zero_iff.mp hj).2
  intro i
  rw [mass,Fin.sum_univ_succAbove _ j,ha]
  exact congrArg _ (hu _ hv i)
lemma quarticColumn_mass (c : QuarticColumn) (t : IncTuple 4) (h : wedgeCol 2 (quarticInclude c) t ≠ 0) (i : Fin 8) : mass t i = (quarticColWeight c i).val := by
  have ht := mass_step c.1.val.1 _ t h _ (fun s hs => mass_step c.1.val.2 _ s hs _ (qhom c.2)) i
  exact ht.trans (by simp [quarticColWeight,Nat.add_assoc])
def quarticKeep (d : Bool) (w : Weight 4) (t : IncTuple 4) := notDeleted d t ∧ ∀ i, mass t i = (w i).val
instance quarticKeepDec (d : Bool) (w : Weight 4) : DecidablePred (quarticKeep d w) := fun t => by unfold quarticKeep notDeleted; infer_instance
abbrev QuarticRow (d : Bool) (w : Weight 4) := Subtype (quarticKeep d w)
abbrev QuarticFiber (w : Weight 4) := {c : QuarticColumn // quarticColWeight c = w}
def quarticBlockZ (d : Bool) (w : Weight 4) : Matrix (QuarticRow d w) (QuarticFiber w) ℤ := fun t c => quarticEntryZ t.val c.val.1.val.1 c.val.1.val.2 c.val.2
private lemma colsDrop {R C D : Type} [Fintype R] [Fintype C] [Fintype D] (A : Matrix R C ℂ) (f : D → C) (h : ∀ c, A.col c = 0 ∨ ∃ d, A.col c = A.col (f d) ∨ A.col c = -A.col (f d)) : A.rank = (A.submatrix id f).rank := by
  apply le_antisymm _ (A.rank_submatrix_le id f)
  simp only [Matrix.rank_eq_finrank_span_cols]; apply Submodule.finrank_mono; apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩; rcases h c with hz|⟨d,hd|hd⟩
  · rw [hz]; exact Submodule.zero_mem _
  · rw [hd]; exact Submodule.subset_span ⟨d,rfl⟩
  · rw [hd]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨d,rfl⟩)
private lemma rowsDrop {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C ℂ) (p : R → Prop) [DecidablePred p] (h : ∀ r, ¬p r → ∀ c, A r c = 0) : A.rank = (A.submatrix (Subtype.val : Subtype p → R) id).rank := by
  rw [← Matrix.rank_transpose, ← Matrix.rank_transpose (A.submatrix _ _), Matrix.transpose_submatrix]; apply colsDrop
  intro r; by_cases hr : p r
  · exact Or.inr ⟨⟨r,hr⟩,Or.inl rfl⟩
  · left; funext c; exact h r hr c
private lemma block_apply (d : Bool) (w : Weight 4) (t : IncTuple 4) (c : Col 2) : blockMatrix 2 d w t c = if quarticKeep d w t then wedgeCol 2 c t else 0 := by
  change @ite _ (quarticKeep d w t) (Classical.propDecidable _) _ _ = _
  rw [Subsingleton.elim (Classical.propDecidable (quarticKeep d w t)) (quarticKeepDec d w t)]
theorem quarticBlock_rank (d : Bool) (w : Weight 4) : (blockMatrix 2 d w).rank = ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank := by
  classical
  let A := blockMatrix 2 d w
  let B := A.submatrix (Subtype.val : QuarticRow d w → _) id
  have hrow : A.rank = B.rank := rowsDrop A (quarticKeep d w) (by intro r h c; simp [A,block_apply,h])
  have ev (r : QuarticRow d w) (a b : Fin 128) (g : Fin 120) : B r (a,b,g) = (quarticEntryZ r.val a b g : ℂ) := by change blockMatrix 2 d w r.val (a,b,g) = _; rw [block_apply,ite_eq_left r.2,wedgeCol_two_entryZ]
  let C := B.submatrix id quarticInclude
  have hcol : B.rank = C.rank := by
    apply colsDrop; rintro ⟨a,b,g⟩
    rcases lt_trichotomy a b with h|h|h
    · right; exact ⟨(⟨(a,b),h⟩,g),Or.inl rfl⟩
    · subst b; left; funext r; change B r (a,a,g) = 0; rw [ev,quarticEntryZ_diag,Int.cast_zero]
    · right; refine ⟨(⟨(b,a),h⟩,g),Or.inr ?_⟩; funext r
      change B r (a,b,g) = -B r (b,a,g); rw [ev,ev,quarticEntryZ_swap r.val a b g,Int.cast_neg]
  let f := (Subtype.val : QuarticFiber w → QuarticColumn)
  have hf : C.rank = (C.submatrix id f).rank := by
    apply colsDrop; intro c; by_cases hc : quarticColWeight c = w
    · exact Or.inr ⟨⟨c,hc⟩,Or.inl rfl⟩
    · left; funext r; change blockMatrix 2 d w r.val (quarticInclude c) = 0
      rw [block_apply,ite_eq_left r.2]; by_contra h; apply hc; funext i; exact Fin.ext ((quarticColumn_mass c r.val h i).symm.trans (r.2.2 i))
  have he : C.submatrix id f = (quarticBlockZ d w).map (Int.cast : ℤ → ℂ) := by ext r c; exact ev r _ _ _
  exact hrow.trans (hcol.trans (hf.trans (congrArg Matrix.rank he)))
theorem blockTotal_quartic (d : Bool) : blockTotal 4 d = ∑ w : Weight 4, ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank := (blockTotal_matrix 2 d).trans (Finset.sum_congr rfl fun w _ => quarticBlock_rank d w)
end
end E8So16InstantonComplex
