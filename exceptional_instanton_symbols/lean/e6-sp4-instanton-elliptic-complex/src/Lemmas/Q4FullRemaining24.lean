import Lemmas.Q4FullWindowsB
import Lemmas.Q4FullFrom27Windows
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] Q4Fine.window q4Matrix q4Weights
theorem full_of_remaining24 (h : ∀ i : Fin 32, i.val ∈ ([0,2,4,5,6,7,8,9,11,12,13,14,15,16,17,18,20,22,23,25,26,27,29,31] : List Nat) → Q4Fine.window false (16*i.val) 16 = q4FastFullData.getD i.val 0) : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply full_from_27_windows
  intro i hi
  by_cases a : i = 3
  · subst i; exact fullWindowsB.1
  by_cases b : i = 19
  · subst i; exact fullWindowsB.2.1
  by_cases c : i = 28
  · subst i; exact fullWindowsB.2.2
  apply h i
  revert hi a b c
  clear h
  fin_cases i <;> decide
end E6Sp4InstantonComplex.Q4Replay
