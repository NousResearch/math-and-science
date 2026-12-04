import Lemmas.GuardedSplitter
namespace V7
noncomputable section
def proper (N d : ℕ) : Prop := 1 < d ∧ d < N ∧ d ∣ N
def cutoff (D N : ℕ) := 2^(D*Nat.sqrt (N.size * N.size.size))
def candidate (D N : ℕ) : ℕ := Id.run do
  let n := N.size
  let U := cutoff D N
  let H := n^6
  for d in List.range' 2 (min U N.sqrt - 1) do
    if N % d = 0 then return d
  if U ≥ N.sqrt then return 0
  for L in List.range' 1 n do
    for s in List.range' 2 (H-1) do
      for a in List.range' 1 H do
        for j in List.range' 1 U do
          for k in List.range' 1 U do
            if k % 2 = 1 then
              let d := trial N U n s a j ((k*N/2^(L+2))%N)
              if 1 < d ∧ d < N ∧ d ∣ N then return d
  return 0
def search (D N : ℕ) := let d := candidate D N; if 1 < d ∧ d < N ∧ d ∣ N then d else 0
theorem searchSafe (D N : ℕ) : search D N = 0 ∨ proper N (search D N) := by
  by_cases h : 1 < candidate D N ∧ candidate D N < N ∧ candidate D N ∣ N
  · exact Or.inr (by simpa only [search, ite_eq_left h, proper] using h)
  · exact Or.inl (by simp only [search, ite_eq_right h])
end
end V7
