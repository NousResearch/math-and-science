import Lemmas.Q4FullWindow160
import Lemmas.Q4FullWindowsA
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] Q4Fine.window q4Matrix q4Weights
/-- The hypothesis excludes exactly the five certified windows (the original 1 and four newly validated windows). -/
theorem full_from_27_windows (h : ∀ i : Fin 32, i.val ∉ ([1,10,21,24,30] : List Nat) → Q4Fine.window false (16*i.val) 16 = q4FastFullData.getD i.val 0) : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply q4Fast_full_from_chunks
  intro i hi
  by_cases e10 : i = 10
  · subst i; exact fullWindow160
  by_cases e21 : i = 21
  · subst i; exact fullWindow336
  by_cases e24 : i = 24
  · subst i; exact fullWindow384
  by_cases e30 : i = 30
  · subst i; exact fullWindow480
  apply h i
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨hi,fun e => e10 (Fin.ext e),fun e => e21 (Fin.ext e),fun e => e24 (Fin.ext e),fun e => e30 (Fin.ext e)⟩
end E6Sp4InstantonComplex.Q4Replay
