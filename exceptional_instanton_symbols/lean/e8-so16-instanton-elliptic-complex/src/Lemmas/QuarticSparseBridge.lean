import Lemmas.QuarticSparseEntries
open private colsDrop from Lemmas.QuarticBlocks
namespace E8So16InstantonComplex.QuarticSparse
open Sparse
open private slots val_sum from Lemmas.QuarticSparseEntries
def column (d : Bool) (c : QuarticColumn) : Row Size := (slots.flatMap (slotRow d c.1.1.1 c.1.1.2 c.2)).insertionSort (fun x y => x.1 ≤ y.1)
lemma column_ok (d c i) : val (column d c) i = val (sparseCol d c) i := by
  simp only [column,sparseCol,val_sum]; exact (List.Perm.map _ ((List.perm_insertionSort _ _).trans (List.mergeSort_perm _ _).symm)).sum_eq
def input (d : Bool) (w : Weight 4) := (cols w).map fun c => column d c.1
private def mkTuple (d k) (h : good d k) : IncTuple 4 := ⟨![k.1,k.2.1,k.2.2.1,k.2.2.2],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1)⟩
private lemma good_tuple {d} (t : IncTuple 4) (h : notDeleted d t) : good d (tupleKey t) := ⟨t.2 (by decide : (0:Fin 4)<1),t.2 (by decide : (1:Fin 4)<2),t.2 (by decide : (2:Fin 4)<3),h.imp_right (fun e => e 0)⟩
private lemma notDel {d k} (h : good d k) : notDeleted d (mkTuple d k h) := by
  rcases h.2.2.2 with he|he
  · exact Or.inl he
  · right; intro j hz; apply he; apply le_antisymm _ (Fin.zero_le _)
    exact ((mkTuple d k h).2.monotone (Fin.zero_le j)).trans_eq hz
private lemma covered (d w) (i : Fin Size) : (∀ c : QuarticFiber w, val (sparseCol d c.1) i = 0) ∨ ∃ r : QuarticRow d w, i = ix (tupleKey r.1) := by
  classical
  obtain ⟨k,rfl⟩ := ix_surj i
  by_cases hg : good d k
  · let t := mkTuple d k hg
    have he : tupleKey t = k := rfl
    by_cases hw : ∀ j, mass t j = (w j).val
    · exact Or.inr ⟨⟨t,notDel hg,hw⟩,congrArg ix he.symm⟩
    · left; intro c; rw [← he,val_tuple,he,ite_eq_left hg]; by_contra hn
      have hwedge : wedgeCol 2 (quarticInclude c.1) t ≠ 0 := by rw [show quarticInclude c.1 = (c.1.1.1.1,c.1.1.1.2,c.1.2) from rfl,wedgeCol_two_entryZ]; exact_mod_cast hn
      exact hw (by intro j; simpa only [c.2] using quarticColumn_mass c.1 t hwedge j)
  · left; intro c; rw [val_raw,ite_eq_right hg]
private lemma getmap {α β} (l : List α) (f : α → β) (i : Fin (l.map f).length) : (l.map f).get i = f (l.get (i.cast (List.length_map _))) := by simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
lemma rank_input (d : Bool) (w : Weight 4) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = (mat (input d w)).rank := by
  classical
  let A := (quarticBlockZ d w).map (Int.cast : ℤ → ℂ)
  let B := mat (input d w)
  let cc (i : Fin (input d w).length) : QuarticFiber w := (cols w).get (i.cast (List.length_map _))
  have cs : Function.Surjective cc := by intro c; obtain ⟨j,hj⟩ := col_cover w c; exact ⟨j.cast (List.length_map _).symm,hj⟩
  let row (r : QuarticRow d w) := ix (tupleKey r.1)
  have ev (j i) : B j i = (val (sparseCol d (cc j).1) i : ℂ) := by
    have hh : (input d w).get j = column d (cc j).1 := getmap (cols w) (fun c : QuarticFiber w => column d c.1) j
    exact congrArg (Int.cast : ℤ → ℂ) ((congrArg (fun z => val z i) hh).trans (column_ok _ _ _))
  have e : B.submatrix id row = (A.submatrix id cc).transpose := by
    ext j r; change B j (row r) = A r (cc j); rw [ev,val_tuple,ite_eq_left (good_tuple r.1 r.2.1)]; rfl
  have br : B.rank = (B.submatrix id row).rank := by
    apply colsDrop; intro i; rcases covered d w i with h|⟨r,hr⟩
    · left; funext j; change B j i = 0; rw [ev,h,Int.cast_zero]
    · right; exact ⟨r,Or.inl (congrArg B.col hr)⟩
  have ar : A.rank = (A.submatrix id cc).rank := by apply colsDrop; intro c; obtain ⟨j,rfl⟩ := cs c; exact Or.inr ⟨j,Or.inl rfl⟩
  exact ar.trans ((Matrix.rank_transpose _).symm.trans ((congrArg Matrix.rank e).symm.trans br.symm))
theorem rank_of_replay (d : Bool) (w : Weight 4) (p : List (Fin Size)) (r : ℕ) (h : replay p (input d w) = some r) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = r := (rank_input d w).trans (matrix_rank_of_replay _ _ _ h)
end E8So16InstantonComplex.QuarticSparse
