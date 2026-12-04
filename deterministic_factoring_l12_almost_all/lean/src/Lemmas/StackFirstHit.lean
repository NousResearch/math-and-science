import Lemmas.StackCountedLoop
namespace V7.Block.Count
variable {k : ℕ}
theorem ascendingIndices (start n : ℕ) : (List.range n).reverse.map (fun j => start+n-1-j) = List.range' start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.reverse_append,List.map_append,List.range'_succ]; simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq]
    refine ⟨by omega,?_⟩
    rw [show start+(n+1)=start+1+n by omega]; exact ih (start+1)
theorem forFromRuns {α : Type*} (body : Cmd (4+k)) (S : α → Mem k) (F : ℕ → α → α) (start n B : ℕ) (ok : ∀ j < n, ∀ a, Runs body (frame (j+1) (S a)) B (frame (j+1) (S (F (start+n-1-j) a)))) (a : α) : Runs (loop body) (frame n (S a)) (n*(B+8*n.size+13)+1) (frame 0 (S ((List.range' start n).foldl (fun u i => F i u) a))) := by
  have h := loopRuns body S (fun j => F (start+n-1-j)) n B ok n le_rfl a
  rw [←ascendingIndices start n,List.foldl_map]; exact h
/-- A sticky answer skips later tests, preserving exactly the first successful index. -/
def keep {α : Type*} (test : ℕ → Option α) (i : ℕ) : Option α → Option α | none => test i | some v => some v
theorem keepFold {α : Type*} (test : ℕ → Option α) (l : List ℕ) (a : Option α) : l.foldl (fun s i => keep test i s) a = a.or (l.findSome? test) := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons i l ih => cases a with
    | some a => exact ih (some a)
    | none => rw [List.foldl_cons,ih]; cases h : test i <;> simp [keep,List.findSome?,h]
theorem firstHitRuns {α : Type*} (body : Cmd (4+k)) (S : Option α → Mem k) (test : ℕ → Option α) (start n B : ℕ) (ok : ∀ j < n, ∀ a, Runs body (frame (j+1) (S a)) B (frame (j+1) (S (keep test (start+n-1-j) a)))) : Runs (loop body) (frame n (S none)) (n*(B+8*n.size+13)+1) (frame 0 (S ((List.range' start n).findSome? test))) := by
  simpa only [keepFold,Option.none_or] using forFromRuns body S (keep test) start n B ok none
end V7.Block.Count
