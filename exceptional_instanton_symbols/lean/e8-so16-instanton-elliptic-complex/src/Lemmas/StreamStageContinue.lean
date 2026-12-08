import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
private theorem step_respects {n} (t) {d f : Table n} (hd : d.Equiv f) (x : Row n) {e} (h : step t d x = some e) : ∃ g, step t f x = some g ∧ e.Equiv g := by
  induction t generalizing x with
  | zero => contradiction
  | succ t ih =>
    cases x with
    | nil => simp only [step,Option.some.injEq] at h ⊢; subst e; exact ⟨_,rfl,hd⟩
    | cons p x =>
      obtain ⟨i,b⟩ := p
      have hx := hd.getElem?_eq (k:=i.val)
      rw [step] at h ⊢
      rw [←hx]
      cases h0 : d[i.val]? with
      | none => rw [h0] at h; cases h; exact ⟨_,rfl,hd.insert _ _⟩
      | some v =>
        rw [h0] at h
        cases v with
        | nil => contradiction
        | cons p y =>
          obtain ⟨j,a⟩ := p
          simp only at h ⊢
          split at h <;> rename_i hh
          · rw [if_pos hh]; exact ih _ h
          · contradiction
private theorem run_respects {n} (l : List (Row n)) {d f : Table n} (hd : d.Equiv f) {e} (h : run l d = some e) : ∃ g, run l f = some g ∧ e.Equiv g := by
  induction l generalizing d f with
  | nil => simp only [run,Option.some.injEq] at h ⊢; subst e; exact ⟨_,rfl,hd⟩
  | cons x l ih =>
    cases hx : step (n+1) d x with
    | none => simp [run,hx] at h
    | some v =>
      obtain ⟨w,hw,hvw⟩ := step_respects _ hd _ hx
      simp only [run,hx,Option.bind_some] at h
      simpa only [run,hw,Option.bind_some] using ih hvw h
private lemma split_run {n} (l r : List (Row n)) (d : Table n) : run (l++r) d = (run l d).bind (run r) := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append,run]; cases step (n+1) d x <;> simp [ih]
def strongCheck {n} (b : List (Row n)) (l : List (Row n)) := (run l (buildBasis b)).map (fun t => t.toList)
lemma continueCheck (a m k : ℕ) (b c z : List (Row 816)) (h : strongCheck b (slice a m) = some (buildBasis c).toList) (hj : checkpoint c (slice (a+m) k) = some z) : checkpoint b (slice a (m+k)) = some z := by
  have hs : slice a (m+k) = slice a m ++ slice (a+m) k := by simp only [slice,List.take_add,List.drop_drop]
  unfold checkpoint at hj ⊢
  unfold strongCheck at h
  cases hr : run (slice a m) (buildBasis b) with
  | none => simp [hr] at h
  | some e =>
    simp only [hr,Option.map_some,Option.some.injEq] at h
    cases ht : run (slice (a+m) k) (buildBasis c) with
    | none => simp [ht] at hj
    | some f =>
      obtain ⟨g,hg,hfg⟩ := run_respects _ (Std.TreeMap.equiv_iff_toList_eq.mpr h.symm) ht
      simp only [ht,Option.map_some,Option.some.injEq] at hj
      rw [hs,split_run,hr,Option.bind_some,hg,Option.map_some,←hj]
      exact congrArg some (congrArg (List.map Prod.snd) hfg.toList_eq.symm)
end E8So16InstantonComplex.Stream
