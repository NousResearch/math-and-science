import Lemmas.Q4FastFullWindow16
namespace E6Sp4InstantonComplex.Q4Replay
/-- Expected ranks of the 32 consecutive groups of 16 fine buckets. -/
def q4FastFullData : List Nat := [1333,449,1429,555,975,691,1139,652,863,1267,446,1322,599,1159,763,824,842,673,1192,532,1365,516,1189,947,523,1265,635,1031,556,1353,522,1031]
attribute [local irreducible] q4FastFineWindow Q4Fine.window q4Weights q4Matrix q4FastFullData
private theorem chunked (n : ℕ) (h : ∀ k < n, Q4Fine.window false (16*k) 16 = q4FastFullData.getD k 0) : Q4Fine.window false 0 (16*n) = ((List.range n).map (fun i => q4FastFullData.getD i 0)).sum := by
  induction n with
  | zero => simp [Q4Fine.window]
  | succ n ih =>
    rw [Nat.mul_succ,Q4Fine.window_add,Nat.zero_add,ih (fun k hk => h k (by omega)),h n (by omega),List.range_succ,List.map_append,List.sum_append]
    simp
/-- The window starting at 16 is already independently certified. Other windows may use any certified rank checker. -/
theorem q4Fast_full_from_chunks (h : ∀ i : Fin 32, i.val ≠ 1 → Q4Fine.window false (16*i.val) 16 = q4FastFullData.getD i.val 0) : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply Q4Fine.total_of_window false 28638 (by decide)
  apply (chunked 32 _).trans
  · decide +kernel
  · intro k hk
    by_cases he : k = 1
    · subst k
      exact q4Fast_full_window16.trans (by decide +kernel)
    · exact h ⟨k,hk⟩ he
end E6Sp4InstantonComplex.Q4Replay
