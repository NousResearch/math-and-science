import Lemmas.Q4Deleted24
import Lemmas.Q4Deleted26
import Lemmas.Q4Deleted28
import Lemmas.Q4Deleted30
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG3 (i : Fin 4) : deletedOK ⟨24+2*i.val,by omega⟩ := by
  fin_cases i
  · exact deleted24
  · exact deleted26
  · exact deleted28
  · exact deleted30
end E6Sp4InstantonComplex.Q4Replay
