import Lemmas.HighestFourRank
import Lemmas.HighestMiddleUpper
namespace E6InstantonComplex.HB
theorem middle_defects (j:Fin 7) (hlo : 2 ≤ j.val) (hhi : j.val < 5) : rk (defect j) = expected j := by
 by_cases h4 : j=4
 · subst j; exact Four.defect_four
 · have hn : j.val ≠ 4 := fun e => h4 (Fin.ext e)
   have h23 : j=2 ∨ j=3 := (show j.val=2 ∨ j.val=3 by omega).imp (fun e => Fin.ext e) (fun e => Fin.ext e)
   exact le_antisymm (Mid.upper j h23) (Mid.lower j h23)
end E6InstantonComplex.HB
