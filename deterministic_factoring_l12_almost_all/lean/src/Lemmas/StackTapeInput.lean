import Lemmas.StackTapeBits
namespace V7.StackTM
open AlmostAllDetFactorL12
abbrev emptyLane := loc 0 []
def duo (P : StackProg) (p : Phase P.k P.q) (io a : Lane) (ws : Fin P.k → Lane) : Snap (Phase P.k P.q) P.k := ⟨p,io,Function.update ws (zeroW P) a⟩
theorem duo_step (P : StackProg) (p q : Phase P.k P.q) (io w : Lane) (ws : Fin P.k → Lane) (a b : Act)
  (h : table P p (io.T io.h) (fun j => ((duo P p io w ws).ws j).T (((duo P p io w ws).ws j).h)) = some (q,a,oneA (zeroW P) b)) : go (table P) (duo P p io w ws) = some (duo P q (work io a) (work w b) ws) := by
  unfold go; rw [show (duo P p io w ws).st=p from rfl,show (duo P p io w ws).io=io from rfl,h]; simp [duo,lane_act]
theorem snoc0 (bs : List Bool) (b : Bool) : Function.update (word 0 bs) (bs.length:ℤ) (sym b) = word 0 (bs++[b]) := by simpa using word_snoc 0 bs b
abbrev lSnap (P : StackProg) (a bs : List Bool) := duo P .load (loc a.length bs) ⟨a.length,word 0 a⟩ (fun _ => emptyLane)
abbrev rSnap (P : StackProg) (bs : List Bool) (j : ℕ) := duo P .rewind ⟨(j:ℤ)-1,word 0 []⟩ ⟨(j:ℤ)-1,word 0 bs⟩ (fun _ => emptyLane)
theorem loadSweep (P : StackProg) (a bs : List Bool) : advances (go (table P)) (bs.length+1) (lSnap P a bs) (rSnap P (a++bs) (a++bs).length) := by
  induction bs generalizing a with
  | nil =>
    refine ⟨_,?_,rfl⟩
    have e := duo_step P .load .rewind (loc (a.length:ℤ) []) ⟨a.length,word 0 a⟩ (fun _ => emptyLane) (.pass .L) (.pass .L) (by simp [table])
    simpa [rSnap,lSnap,work,Dir.delta,loc,word,sub_eq_add_neg] using e
  | cons b bs ih =>
    refine ⟨lSnap P (a++[b]) bs,?_,?_⟩
    · have e := duo_step P .load .load (loc (a.length:ℤ) (b::bs)) ⟨a.length,word 0 a⟩ (fun _ => emptyLane) (.write .blank .R) (.write (sym b) .R) (by simp [table])
      simpa [lSnap,work,Dir.delta,snoc0] using (show go (table P) (lSnap P a (b::bs)) = some (duo P .load (loc (a.length+1) bs) (work ⟨a.length,word 0 a⟩ (.write (sym b) .R)) (fun _ => emptyLane)) by simpa using e)
    · simpa [List.append_assoc] using ih (a++[b])
def inputConf (P : StackProg) (bs : List Bool) : Fin P.q × Store P := (zeroQ P, fun i => if i=zeroW P then bs else [])
theorem rewindSweep (P : StackProg) (bs : List Bool) (j : ℕ) (hj : j ≤ bs.length) : advances (go (table P)) (j+1) (rSnap P bs j) (runSnap P emptyLane (fun _ => 0) (inputConf P bs)) := by
  induction j with
  | zero =>
    refine ⟨_,?_,rfl⟩
    have e := duo_step P .rewind (.run (zeroQ P)) ⟨-1,word 0 []⟩ ⟨-1,word 0 bs⟩ (fun _ => emptyLane) (.pass .R) (.pass .R) (by simp [duo,table,word_below 0 (-1) bs (by decide)])
    convert e using 1
    congr 2
    simp [duo, work, Dir.delta, inputConf, runSnap,loc]
    funext i; by_cases h : i=zeroW P <;> simp [h,Function.update_of_ne]
  | succ j ih =>
    refine ⟨rSnap P bs j,?_,ih (by omega)⟩
    have hj' : j<bs.length := by omega
    have hz : word 0 bs (j:ℤ) ≠ .blank := by
      have he : word 0 bs (j:ℤ) = sym bs[j] := by simpa [List.getElem?_eq_getElem hj'] using word_at 0 bs j
      rw [he]; exact sym_ne _
    have e := duo_step P .rewind .rewind ⟨j,word 0 []⟩ ⟨j,word 0 bs⟩ (fun _ => emptyLane) (.pass .L) (.pass .L) (by simp [duo,table,hz])
    simpa [rSnap,work,Dir.delta,sub_eq_add_neg] using e
theorem inputRun (P : StackProg) (bs : List Bool) : advances (go (table P)) (2*(bs.length+1)) (lSnap P [] bs) (runSnap P emptyLane (fun _ => 0) (inputConf P bs)) := by
  have h := loadSweep P [] bs
  simp only [List.nil_append] at h
  simpa [two_mul] using join h (rewindSweep P bs _ le_rfl)
noncomputable abbrev compiled (P : StackProg) := machine (.load : Phase P.k P.q) (table P)
noncomputable abbrev compileCfg (P : StackProg) := enc (.load : Phase P.k P.q) (table P)
end V7.StackTM
