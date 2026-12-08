import Lemmas.Q4Full462Pair
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] q4FastFineWindow Q4Fine.window
set_option Elab.async false
theorem packed_halves (a l m s t : Nat) (h : q4FastFineWindow false a l = s) (h' : q4FastFineWindow false (a+l) m = t) : q4FastFineWindow false a (l+m) = s+t := by
  rw [q4Fast_fine_window_eq, Q4Fine.window_add, ← q4Fast_fine_window_eq, h,h']
#check packed_halves
end E6Sp4InstantonComplex.Q4Replay
