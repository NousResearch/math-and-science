import Lemmas.StreamLiteralTree
namespace E8So16InstantonComplex.Del730
open Sparse QuarticSparse E8So16InstantonComplex.Stream
open private combine from Lemmas.StreamLiteralTree
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
private lemma entry_cut (c : QuarticColumn) (i : Fin Size) : val (column true c) i = if i.val%128 = 0 then 0 else val (column false c) i := by
  obtain ⟨k,rfl⟩ := ix_surj i
  rw [column_ok,column_ok,val_raw,val_raw]
  have he : (ix k).val%128=k.1.val := by have := k.1.isLt; dsimp [ix]; omega
  rw [he]; by_cases h : k.1=0 <;> simp [good,h,Fin.val_eq_zero_iff]
private lemma true_range (j : Fin 816) (k : Fin Size) : val ((input true W)[j.val]!) k = if k.val%128=0 then 0 else val (access j) k := by
  have hf : input false W = original := (fast_eq false W).symm.trans original_ok
  have hlen : (cols W).length = 816 := by simpa only [input,List.length_map] using (congrArg List.length hf).trans count816
  have hj : j.val < (cols W).length := by rw [hlen]; exact j.isLt
  rw [access_ok]; unfold original816; rw [← hf]
  have et (d : Bool) : (input d W)[j.val]! = column d ((cols W)[j.val]'hj).val := List.getElem!_of_getElem? (by simp [input,List.getElem?_map,List.getElem?_eq_getElem hj])
  rw [et,et,entry_cut]
private theorem lcheck : ∀ i, leftCheck tree access i := by
  have hl : ((List.finRange 816).drop 0).all (leftCheck tree access) := by
    apply combine _ _ _ _ left0; apply combine _ _ _ _ left1; apply combine _ _ _ _ left2; apply combine _ _ _ _ left3; apply combine _ _ _ _ left4; decide +kernel
  exact fun j => List.all_eq_true.mp hl j (List.mem_finRange j)
private theorem rcheck : ∀ q ∈ tree.items, rightCheck tree access q := by
  have hr : (tree.items.drop 0).all (rightCheck tree access) := by
    apply combine _ _ _ _ right0; apply combine _ _ _ _ right1; apply combine _ _ _ _ right2; apply combine _ _ _ _ right3; apply combine _ _ _ _ right4; apply combine _ _ _ _ right5; decide +kernel
  exact List.all_eq_true.mp hr
def cut := (tree.items.filter (fun q => q.1%128 != 0)).map Prod.snd
private lemma rank_list {n m} (x : List (Row n)) (hx : x.length = m) : (mat x).rank = (Matrix.of fun (j : Fin m) (k : Fin n) => (val (x[j.val]!) k : ℂ)).rank := by
  subst m; congr 1; ext j k; simp [mat,vec,List.get_eq_getElem]
private lemma literalW : qRank true W = Module.finrank ℂ (space cut) := by
  have hf : input false W = original := (fast_eq false W).symm.trans original_ok
  have hlen : (input true W).length = 816 := by simpa only [input,List.length_map] using (congrArg List.length hf).trans count816
  rw [qRank,rank_input,rank_list _ hlen,Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun S : Submodule ℂ (Fin 816 → ℂ) => Module.finrank ℂ S)
  let A := Matrix.of fun (j : Fin 816) (k : Fin Size) => (val ((input true W)[j.val]!) k : ℂ)
  change Submodule.span ℂ (Set.range A.col) = space cut
  have he (k : Fin Size) : A.col k = if k.val%128=0 then 0 else vec ((tree.find k.val).getD []) := by
    ext j; change (val ((input true W)[j.val]!) k : ℂ) = _; rw [true_range,← entries tree access lcheck rcheck j k]; split <;> simp [vec]
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩; rw [he]; split
    · exact Submodule.zero_mem _
    · rename_i hn; cases h : tree.find k.val with
      | none => have hz : vec (n:=816) [] = 0 := by ext; simp [vec,val]
                exact hz ▸ (Submodule.zero_mem _)
      | some v => apply mem_space; apply List.mem_map.mpr; exact ⟨(k.val,v),List.mem_filter.mpr ⟨tree.found _ _ h,by simpa using hn⟩,rfl⟩
  · apply space_le.mpr; intro v hv; obtain ⟨⟨k,v⟩,hk,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hk; have hh := rcheck (k,v) hm
    simp only [rightCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    apply Submodule.subset_span; refine ⟨⟨k,hh.1.1⟩,?_⟩; rw [he]; simp [show k%128 ≠ 0 by simpa using hn,hh.1.2]
theorem literal : qRank true (deletedDecode8 4793481) = Module.finrank ℂ (space cut) := by
  have h : deletedDecode8 4793481 = W ∘ Fin.revPerm := by decide +kernel
  rw [h,quartic_perm_rank]; exact literalW
end E8So16InstantonComplex.Del730
