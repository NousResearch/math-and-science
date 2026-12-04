import Lemmas.StackGuardSearch
namespace V7.GuardNat
/-- A latched divisor outranks every trial, even if it is later rejected by the final checker. -/
theorem firstWithLatch (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N U n root : ℕ) :
  let ds := firstIndex 2 (min U root-1) (fun d => if N%d=0 then some d else none)
  let ts := firstIndex 1 n fun L => firstIndex 2 (n^6-1) fun s => firstIndex 1 (n^6) fun a => firstIndex 1 U fun j => firstIndex 1 U fun k => if k%2=1 then let d := f U n s a j ((k*N/2^(L+2))%N); if 1<d ∧ d<N ∧ d∣N then some d else none else none
  let d := (ds.or (if root ≤ U then none else ts)).getD 0
  (if 1 < d ∧ d < N ∧ d ∣ N then d else 0) = firstWith f N U n root := by
  dsimp only [firstWith]
  generalize V7.firstIndex 2 (min U root-1) _ = ds
  cases ds <;> by_cases h : root ≤ U <;> simp [h]
end V7.GuardNat
