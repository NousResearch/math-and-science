import Lemmas.RelQuarticRowsA
import Lemmas.RelQuarticFast
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
noncomputable def fPart (a : ℕ) := (List.range' (a*32) 32).all fun j => decide (9072 ≤ j) || fastR j
theorem part_sound (a : ℕ) (h : fPart a) : rPart a := by
  apply List.all_eq_true.mpr; intro j hj; have hh := List.all_eq_true.mp h j hj; rcases Bool.or_eq_true_iff.mp hh with t|t
  · exact Bool.or_eq_true_iff.mpr (.inl t)
  · exact Bool.or_eq_true_iff.mpr (.inr (fast_sound j t))
example (i : Fin 4) : rPart (i.val+48) = true := by apply part_sound; fin_cases i <;> decide +kernel
end F4Sp3Sp1InstantonComplex.RelQ
