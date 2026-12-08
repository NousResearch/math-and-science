import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
open C3Sparse ZRows
def zipR : ℕ → R → R → R
| 0,r,s => r++s
| _+1,[],s => s
| _+1,r,[] => r
| f+1,(k,v)::r,(j,w)::t => if k<j then (k,v)::zipR f r ((j,w)::t) else if k=j then let a := v+w; if a=0 then zipR f r t else (k,a)::zipR f r t else (j,w)::zipR f ((k,v)::r) t
lemma val_zip (f : ℕ) (r s : R) (a : ℕ) : val (zipR f r s) a = val r a+val s a := by
 induction f generalizing r s with
 | zero => exact valAppend _ _ _
 | succ f ih =>
  cases r with
  | nil => simp [zipR,val]
  | cons p r => cases s with
    | nil => simp [zipR,val]
    | cons q s => rcases p with ⟨k,v⟩; rcases q with ⟨j,w⟩; simp only [zipR]; split_ifs <;> simp only [valCons,ih] <;> split_ifs <;> omega
def foldRows (r : R) := r.foldr (fun q s => zipR 400 (scale q.2 (vw q.1)) s) []
lemma fold_spec (r : R) (a : ℕ) : val (foldRows r) a = val (combine vw r) a := by
 induction r with
 | nil => rfl
 | cons q r ih => change val (zipR 400 (scale q.2 (vw q.1)) (foldRows r)) a = val (scale q.2 (vw q.1) ++ combine vw r) a; rw [val_zip,valAppend,ih]
lemma zero_complete (r : R) (h : ∀ a,val r a=0) : zeroR r := by
 apply List.all_eq_true.mpr; intro p hp; rcases p with ⟨k,v⟩; have h' := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
 have H := acc_eval r k; rw [Std.TreeMap.getD_eq_getD_getElem?,h',h] at H; simpa using H
noncomputable def testFast (n : ℕ) := let x := T.atN n; if x=0 then true else match unpackR 256 x with | [] => false | (k,d)::r => decide (k=n ∧ d≠0) && r.all (fun a => decide (a.1<n)) && (foldRows ((k,d)::r)).isEmpty
lemma fast_sound (n : ℕ) (h : testFast n) : test n := by
 unfold testFast at h; unfold test; dsimp only at h ⊢; split <;> rename_i hh
 · rfl
 · simp only [hh,ite_false] at h; cases he : unpackR 256 (T.atN n) with
   | nil => simp [he] at h
   | cons p r => rcases p with ⟨k,d⟩; simp only [he,Bool.and_eq_true_iff] at h ⊢; refine ⟨h.1,zero_complete _ (fun a => ?_)⟩; rw [←fold_spec,List.isEmpty_iff.mp h.2]; rfl
end F4Sp3Sp1InstantonComplex.FourSyz
