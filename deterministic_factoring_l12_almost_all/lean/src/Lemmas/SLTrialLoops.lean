import Lemmas.SLTrialMeasure
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
def capacity (b:R→ℕ) : Cmd → ℕ
 | .skip | .lit .. | .set .. => 1
 | .seq p q => capacity b p + capacity b q
 | .cond _ p q => 1+capacity b p+capacity b q
 | .rep r p => 1+b r*(1+capacity b p)
def valid (b:R→ℕ) : Cmd → Mem → Prop
 | .skip,_ | .lit ..,_ | .set ..,_ => True
 | .seq p q,v => valid b p v ∧ valid b q (p.eval v)
 | .cond r p q,v => if v r=0 then valid b p v else valid b q v
 | .rep r p,v => v r≤b r ∧ ∀ j<v r,valid b p (p.eval^[j] v)
lemma workCap (b:R→ℕ) (p:Cmd) (v:Mem) (h:valid b p v) : work p v ≤ capacity b p := by
  induction p generalizing v with
  | skip | lit | set => rfl
  | seq p q a c => exact Nat.add_le_add (a _ h.1) (c _ h.2)
  | cond r p q a c => by_cases e:v r=0 <;> simp only [valid,e,ite_true,ite_false] at h <;> simp only [work,capacity,e,ite_true,ite_false] <;> first | have := a _ h;omega | have := c _ h;omega
  | rep r p a =>
    obtain ⟨le,ok⟩ := h
    have H := Finset.sum_le_sum (s:=Finset.range (v r)) (fun i hi => a _ (ok i (Finset.mem_range.mp hi)))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at H
    have m := Nat.mul_le_mul_right (capacity b p) le
    simp only [work,capacity,Nat.mul_add,Nat.mul_one];omega
def flat : Cmd → Bool
 | .seq p q | .cond _ p q => flat p && flat q | .rep .. => false | _ => true
lemma flatOK (b:R→ℕ) (p:Cmd) (hf:flat p=true) (v:Mem) : valid b p v := by
  induction p generalizing v with
  | skip | lit | set => trivial
  | rep => contradiction
  | seq p q a c => obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hf;exact ⟨a l _,c r _⟩
  | cond x p q a c => obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hf;unfold valid;split <;> first | exact a l _ | exact c r _
lemma iterKeep (p:Cmd) (i:R) (h:avoids i p=true) (v:Mem) (j:ℕ) : (p.eval^[j] v) i=v i := by induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply',avoidsFrame _ h,ih]
lemma invOK (b:R→ℕ) (v:Mem) (h:(v 0).size≤b 56) : valid b invCode v := by
  refine ⟨⟨flatOK _ _ (by decide) _,?_,fun _ _ => flatOK _ _ (by decide) _⟩,flatOK _ _ (by decide) _⟩
  change invInit.eval v 56≤_;unfold invInit;trialCalc;exact h
lemma curveOK (b:R→ℕ) (v:Mem) (h:(v 0).size≤b 56) : valid b curveCode v := by
  have chordOK (t:Mem) (ht:(t 0).size≤b 56) : valid b chordGuard t := by
    refine ⟨⟨flatOK _ _ (by decide) _,invOK _ _ ?_⟩,flatOK _ _ (by decide) _⟩;keepCells;exact ht
  refine ⟨⟨flatOK _ _ (by decide) _,invOK _ _ ?_⟩,?_⟩
  · keepCells;exact h
  · change (if _ then valid b curveRest _ else True);split
    · refine ⟨flatOK _ _ (by decide) _,?_⟩
      change (if _ then True else valid b chordGuard _);split
      · trivial
      · apply chordOK;keepCells;exact h
    · trivial
lemma tickOK (b:R→ℕ) (v:Mem) (h:(v 0).size≤b 56) : valid b bitTick v := by
  refine ⟨flatOK _ _ (by decide) _,?_⟩;change (if _ then valid b curveCode _ else True);split
  · apply curveOK;keepCells;exact h
  · trivial
lemma scalarOK (b:R→ℕ) (v:Mem) (hn:(v 0).size≤b 56) (hr:(v 8).size-1≤b 10) : valid b scalar v := by
  refine ⟨flatOK _ _ (by decide) _,?_,?_⟩
  · change scalarInit.eval v 10≤_;unfold scalarInit;trialCalc;exact hr
  · intro j _;apply tickOK;rw [iterKeep _ 0 (by decide)];keepCells;exact hn
lemma rowOK (b:R→ℕ) (v:Mem) (hn:(v 0).size≤b 56) (hr:(v 8).size-1≤b 10) (hk:v 2+2≤b 11) : valid b rowTick v := by
  refine ⟨⟨flatOK _ _ (by decide) _,?_⟩,flatOK _ _ (by decide) _⟩
  change (if _ then True else valid b (.rep 11 scalar) _);split
  · trivial
  · constructor
    · unfold rowPrep;trialCalc;exact hk
    · intro j _;apply scalarOK <;> rw [iterKeep _ _ (by decide)] <;> keepCells <;> assumption
lemma checksOK (b:R→ℕ) (is:List R) (v:Mem) (hn:(v 0).size≤b 56) : valid b (checkList is) v := by
  induction is generalizing v with
  | nil => trivial
  | cons i is ih =>
    constructor
    · change (if _ then valid b (.seq _ invCode) v else True);split
      · refine ⟨trivial,invOK _ _ ?_⟩;change (((Stmt.set .copy 47 i i).eval v) 0).size≤_;trialCalc;exact hn
      · trivial
    · apply ih;rw [avoidsFrame _ (i:=0) (by rfl)];exact hn
lemma cursor (v:Mem) (j:ℕ) : (rowTick.eval^[j] v) 8=v 8+j := by induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply',rowCount,ih];omega
def loopCaps (N U n:ℕ) (i:R) : ℕ := if i=56 then N.size else if i=9 then U else if i=10 then (U+3).size else n+2
theorem rowsOK (N U n:ℕ) (t:Mem) (t0:t 0=N) (t2:t 2=n) (t8:t 8=3) (t9:t 9=U-2) : valid (loopCaps N U n) (.rep 9 rowTick) t := by
  constructor
  · change t 9≤U;rw [t9];omega
  · intro j hj;rw [t9] at hj;apply rowOK
    · rw [iterKeep rowTick 0 (by decide) t j,t0];exact le_rfl
    · rw [cursor,t8];exact (Nat.sub_le ..).trans (Nat.size_le_size (show 3+j≤U+3 by omega))
    · rw [iterKeep rowTick 2 (by decide) t j,t2];exact le_rfl
end V7.SL.Trial
