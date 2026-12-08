import Lemmas.Q4FullRemaining24
import Lemmas.Q4FullWindowsAB4
import Lemmas.Q4FullWindow112
import Lemmas.Q4FullWindow192
import Lemmas.Q4FullWindow416
import Lemmas.Q4R9Low
import Lemmas.Q4R9Mid
import Lemmas.Q4R9Upper
import Lemmas.Q4EndW400
import Lemmas.Q4EndW432
import Lemmas.Q4EndW464
import Lemmas.Q4EndW496
namespace E6Sp4InstantonComplex
open Q4Replay
attribute [local irreducible] Q4Fine.window q4Weights q4Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem q4_full_matrix_sum : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply full_of_remaining24
  intro i hi
  fin_cases i
  · exact r9Low.1
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9Low.2.1
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9Low.2.2.1
  · exact fullWindowsAB4.1
  · exact r9Low.2.2.2
  · exact fullWindow112
  · exact r9Mid.1
  · exact r9Mid.2.1
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9Mid.2.2.1
  · exact fullWindow192
  · exact r9Mid.2.2.2.1
  · exact fullWindowsAB4.2.1
  · exact fullWindowsAB4.2.2.1
  · exact r9Mid.2.2.2.2
  · exact fullWindowsAB4.2.2.2
  · exact r9Upper.1
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9Upper.2.1
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9Upper.2.2.1
  · exact r9Upper.2.2.2
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9End400
  · exact fullWindow416
  · exact r9End432
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9End464
  · exact False.elim (of_decide_eq_false rfl hi)
  · exact r9End496
end E6Sp4InstantonComplex
