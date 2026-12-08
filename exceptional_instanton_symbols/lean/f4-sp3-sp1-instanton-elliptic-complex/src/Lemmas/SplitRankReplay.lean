import Lemmas.SplitRankGen
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
def addTerm (k : ℕ) (z : ℤ) : Row ℕ → Row ℕ
| [] => [(k,z)]
| (j,w)::l => if k < j then (k,z)::(j,w)::l else if k = j then (j,z+w)::l else (j,w)::addTerm k z l
lemma eval_addTerm (k : ℕ) (z : ℤ) (l : Row ℕ) (a : ℕ) : val (addTerm k z l) a = (if k=a then z else 0)+val l a := by
 induction l with
 | nil => simp [addTerm,val]
 | cons q l ih =>
   rcases q with ⟨j,w⟩
   simp only [addTerm]; split
   · rfl
   · split
     · rename_i h; subst j; simp only [valCons]; split_ifs <;> omega
     · rw [valCons,ih,valCons]; omega
def normalize : Row ℕ → Row ℕ
| [] => []
| (k,z)::l => addTerm k z (normalize l)
lemma eval_normalize (l : Row ℕ) (a : ℕ) : val (normalize l) a = val l a := by
 induction l with
 | nil => rfl
 | cons q l ih => cases q; rw [normalize,eval_addTerm,ih]; rfl
lemma valZero (l : Row ℕ) (h : l.all (fun q => q.2 == 0)) (a : ℕ) : val l a = 0 := by
 induction l with
 | nil => rfl
 | cons q l ih =>
   rw [List.all_cons,Bool.and_eq_true_iff] at h
   obtain ⟨hq,hr⟩ := h
   rcases q with ⟨k,z⟩; rw [valCons,ih hr,show z=0 from beq_iff_eq.mp hq]; simp
lemma val_scale' (d : ℤ) (l : Row ℕ) (a : ℕ) : val (scale d l) a = d*val l a := by
 induction l with
 | nil => simp [val,scale]
 | cons q l ih => rcases q with ⟨k,z⟩; change val ((k,d*z)::scale d l) a = _; rw [valCons,ih,valCons,mul_add]; split_ifs <;> simp
lemma val_combine' {J} (w : J → Row ℕ) (l : List (J×ℤ)) (a : ℕ) : val (combine w l) a = (l.map (fun p => p.2*val (w p.1) a)).sum := by
 induction l with
 | nil => rfl
 | cons q l ih => change val (scale q.2 (w q.1) ++ combine w l) a = _; rw [valAppend,val_scale',ih]; rfl
def onestep {I J} (v : I → Row ℕ) (w : J → Row ℕ) (d : I → ℤ) (f : I → List (J×ℤ)) (i : I) := decide (d i ≠ 0) && (normalize (scale (d i) (v i) ++ scale (-1) (combine w (f i)))).all (fun q => q.2 == 0)
lemma replay {I J} {v : I → Row ℕ} {w : J → Row ℕ} {d : I → ℤ} {f : I → List (J×ℤ)} (h : ∀ i, onestep v w d f i = true) : Combinations (fun i => val (v i)) (fun j => val (w j)) := by
 intro i; obtain ⟨hd,hz⟩ := Bool.and_eq_true_iff.mp (h i)
 refine ⟨d i,f i,of_decide_eq_true hd,fun a => ?_⟩
 have H := valZero _ hz a
 rw [eval_normalize,valAppend,val_scale',val_scale',val_combine'] at H
 exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,neg_one_mul] using H)
end F4Sp3Sp1InstantonComplex.C3Sparse
