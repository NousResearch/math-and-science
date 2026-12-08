import Lemmas.Q4Deleted40
import Lemmas.Q4Deleted42
import Lemmas.Q4Deleted44
import Lemmas.Q4Deleted46
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG5 (i : Fin 4) : deletedOK ⟨40+2*i.val,by omega⟩ := by
  fin_cases i
  · exact deleted40
  · exact deleted42
  · exact deleted44
  · exact deleted46
end E6Sp4InstantonComplex.Q4Replay
