import Lemmas.Q4Deleted8
import Lemmas.Q4Deleted10
import Lemmas.Q4Deleted12
import Lemmas.Q4Deleted14
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG1 (i : Fin 4) : deletedOK ⟨8+2*i.val,by omega⟩ := by
  fin_cases i
  · exact deleted8
  · exact deleted10
  · exact deleted12
  · exact deleted14
end E6Sp4InstantonComplex.Q4Replay
