import Lemmas.SearchSource
namespace V7
noncomputable section
private def stepOpt : Option ℕ → Id (ForInStep (Option ℕ × Unit))
  | some d => pure (.done (some d, ()))
  | none => pure (.yield (none, ()))
private theorem scanOpt (xs : List ℕ) (f : ℕ → Option ℕ) :
  forIn xs (none, ()) (fun x _ => stepOpt (f x)) = ((xs.findSome? f), ()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons,List.findSome?_cons]; cases h : f x with | none => exact ih | some d => rfl
private theorem condOpt (c : Prop) [Decidable c] (x y : Option ℕ) : (if c then stepOpt x else stepOpt y) = stepOpt (if c then x else y) := by split <;> rfl
set_option linter.auxLemma false in
private theorem matchOpt (x : Option ℕ) : Break.runK.match_1 (fun _ => Id (ForInStep (Option ℕ × Unit))) x (fun r => stepOpt (some r)) (fun _ => stepOpt none) = stepOpt x := by cases x <;> rfl
set_option linter.auxLemma false in
private theorem matchVal (x : Option ℕ) (b : ℕ) : Break.runK.match_1 (fun _ => Id ℕ) x (fun r => r) (fun _ => b) = x.getD b := by cases x <;> rfl
private def tdiv (D N : ℕ) := (List.range' 2 (min (cutoff D N) N.sqrt - 1)).findSome? (fun d => if N%d=0 then some d else none)
private def tries (D N : ℕ) := (List.range' 1 N.size).findSome? fun L => (List.range' 2 (N.size^6-1)).findSome? fun s => (List.range' 1 (N.size^6)).findSome? fun a => (List.range' 1 (cutoff D N)).findSome? fun j => (List.range' 1 (cutoff D N)).findSome? fun k => if k%2=1 then let d := trial N (cutoff D N) N.size s a j ((k*N/2^(L+2))%N); if 1<d ∧ d<N ∧ d∣N then some d else none else none
private theorem candEq (D N : ℕ) : candidate D N = ((tdiv D N).getD (if N.sqrt ≤ cutoff D N then 0 else (tries D N).getD 0)) := by
  unfold candidate tdiv tries
  simp only [Id.run,bind,pure]
  simp only [show ∀ d : ℕ, ForInStep.done (some d, ()) = stepOpt (some d) from fun _ => rfl, show ForInStep.yield (none, ()) = stepOpt none from rfl, condOpt, scanOpt,matchOpt,matchVal]
private theorem tdivSpec {D N d : ℕ} (hN : 4 ≤ N) (hd : tdiv D N = some d) : proper N d := by
  unfold tdiv at hd
  obtain ⟨e,he,h⟩ := List.exists_of_findSome?_eq_some hd
  obtain ⟨h1,h2⟩ := List.mem_range'_1.mp he
  by_cases hz : N%e=0
  · simp only [ite_eq_left hz,Option.some.injEq] at h
    subst d
    exact ⟨by omega,by have := Nat.sqrt_lt_self (by omega : 1 < N); omega,Nat.dvd_iff_mod_eq_zero.mpr hz⟩
  · simp [hz] at h
private theorem tdivNone {D N : ℕ} (hN : 4 ≤ N) (hn : ¬ N.Prime) : tdiv D N = none ↔ cutoff D N < N.minFac := by
  rw [tdiv,List.findSome?_eq_none_iff]
  have hm := Nat.minFac_prime (by omega : N ≠ 1) |>.two_le
  have hsq := Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < N) hn)
  constructor
  · intro h; by_contra! hle
    have H := h N.minFac (List.mem_range'_1.mpr ⟨hm,by omega⟩)
    simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N)] at H
  · intro h d hd; obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hd
    split <;> rename_i hh
    · have := Nat.minFac_le_of_dvd hl (Nat.dvd_iff_mod_eq_zero.mpr hh); omega
    · rfl
private theorem triesSpec {D N d : ℕ} (hd : tries D N = some d) : proper N d := by
  unfold tries at hd
  obtain ⟨L,_,h⟩ := List.exists_of_findSome?_eq_some hd
  obtain ⟨s,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨j,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h; assumption
    · cases h
  · cases h
/-- The guarded trials tested by the actual source, including its endpoint conventions. -/
def missesAllTrials (D N : ℕ) := ∀ L ∈ List.range' 1 N.size, ∀ s ∈ List.range' 2 (N.size^6-1), ∀ a ∈ List.range' 1 (N.size^6), ∀ j ∈ List.range' 1 (cutoff D N), ∀ k ∈ List.range' 1 (cutoff D N), k%2=1 → ¬ proper N (trial N (cutoff D N) N.size s a j ((k*N/2^(L+2))%N))
private theorem triesNone (D N : ℕ) : tries D N = none ↔ missesAllTrials D N := by
  simp only [tries,missesAllTrials,List.findSome?_eq_none_iff,proper,ite_eq_right_iff,Option.some_ne_none,imp_false]
theorem searchFailsIff {D N : ℕ} (hN : 4 ≤ N) (hn : ¬ N.Prime) : search D N = 0 ↔ cutoff D N < N.minFac ∧ missesAllTrials D N := by
  rw [← tdivNone hN hn, ← triesNone]
  simp only [search,candEq]
  cases hd : tdiv D N with
  | some d => obtain ⟨h1,h2,h3⟩ := tdivSpec hN hd; simp [h1,h2,h3,show d ≠ 0 by omega]
  | none =>
    have hsq := Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < N) hn)
    have hlt : ¬ N.sqrt ≤ cutoff D N := not_le.mpr ((tdivNone hN hn |>.mp hd).trans_le hsq)
    simp only [Option.getD_none,ite_eq_right hlt,true_and]
    cases ht : tries D N with
    | none => simp
    | some d => obtain ⟨h1,h2,h3⟩ := triesSpec ht; simp [h1,h2,h3,show d ≠ 0 by omega]
end
end V7
