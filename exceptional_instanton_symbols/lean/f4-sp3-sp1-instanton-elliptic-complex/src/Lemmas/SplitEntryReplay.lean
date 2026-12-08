import Lemmas.BilCF
import Lemmas.SplitColumns
namespace F4Sp3Sp1InstantonComplex
abbrev lidx (i : Fin 28) := lo (ix14 i)
abbrev hidx (i : Fin 28) := hi (ix14 i)
def rzR (g : Fin 24) (i j : Fin 28) := signedZ g (lidx i) (lidx j) - eps i * eps j * signedZ g (hidx i) (hidx j)
def rzI (g : Fin 24) (i j : Fin 28) := eps j * signedZ g (lidx i) (hidx j) + eps i * signedZ g (hidx i) (lidx j)
def realMode (g : Fin 24) : Bool := if g.val < 9 then g.val%3 == 1 else g.val < 21 && (g.val-9)%2 == 0
def outR (F : Fin 24 → ℤ) (g : Fin 24) := if g = 22 then 2*(F 22 + F 23) else if realMode g then 2*F g else 0
def outI (F : Fin 24 → ℤ) (g : Fin 24) := if g = 23 then 2*(F 23 - F 22) else if g = 22 ∨ realMode g then 0 else -2*F g
set_option maxHeartbeats 96000000
set_option maxRecDepth 100000
theorem split_entry_replay (g : Fin 24) (i j : Fin 28) (h : i < j) : rzR g i j = outR (fun s => splitEntry s i j) g ∧ rzI g i j = outI (fun s => splitEntry s i j) g := by
  simp only [fastSplitEntry_spec]; revert h j i; fin_cases g <;> decide +kernel
end F4Sp3Sp1InstantonComplex
