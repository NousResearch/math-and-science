import Lemmas.StackFirstHit
import Lemmas.StackBinarySuccessor
import Lemmas.SearchWitness
namespace V7
noncomputable section
abbrev firstIndex {α : Type*} (start count : ℕ) (f : ℕ → Option α) := (List.range' start count).findSome? f
def firstDivisor (D N : ℕ) := firstIndex 2 (min (cutoff D N) N.sqrt-1) fun d => if N%d=0 then some d else none
def firstTrial (D N : ℕ) := firstIndex 1 N.size fun L => firstIndex 2 (N.size^6-1) fun s => firstIndex 1 (N.size^6) fun a => firstIndex 1 (cutoff D N) fun j => firstIndex 1 (cutoff D N) fun k => if k%2=1 then let d := trial N (cutoff D N) N.size s a j ((k*N/2^(L+2))%N); if 1<d ∧ d<N ∧ d∣N then some d else none else none
private def returnStep : Option ℕ → Id (ForInStep (Option ℕ × Unit)) | some d => pure (.done (some d, ())) | none => pure (.yield (none, ()))
private theorem returnScan (xs : List ℕ) (f : ℕ → Option ℕ) : forIn xs (none, ()) (fun x _ => returnStep (f x)) = ((xs.findSome? f), ()) := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.forIn_cons,List.findSome?_cons]; cases h : f x with | none => exact ih | some d => rfl
private theorem returnIf (c : Prop) [Decidable c] (x y : Option ℕ) : (if c then returnStep x else returnStep y) = returnStep (if c then x else y) := by split <;> rfl
set_option linter.auxLemma false in
private theorem returnMatch (x : Option ℕ) : Break.runK.match_1 (fun _ => Id (ForInStep (Option ℕ × Unit))) x (fun r => returnStep (some r)) (fun _ => returnStep none) = returnStep x := by cases x <;> rfl
set_option linter.auxLemma false in
private theorem returnVal (x : Option ℕ) (b : ℕ) : Break.runK.match_1 (fun _ => Id ℕ) x (fun r => r) (fun _ => b) = x.getD b := by cases x <;> rfl
theorem candidateFirstHit (D N : ℕ) : candidate D N = (firstDivisor D N).getD (if N.sqrt ≤ cutoff D N then 0 else (firstTrial D N).getD 0) := by
  unfold candidate firstDivisor firstTrial firstIndex
  simp only [Id.run,bind,pure]
  simp only [show ∀ d : ℕ, ForInStep.done (some d, ()) = returnStep (some d) from fun _ => rfl, show ForInStep.yield (none, ()) = returnStep none from rfl, returnIf, returnScan,returnMatch,returnVal]
theorem searchFirstHit (D N : ℕ) : let d := (firstDivisor D N).getD (if N.sqrt ≤ cutoff D N then 0 else (firstTrial D N).getD 0); search D N = if 1<d ∧ d<N ∧ d∣N then d else 0 := by unfold search; rw [candidateFirstHit]
end
end V7
