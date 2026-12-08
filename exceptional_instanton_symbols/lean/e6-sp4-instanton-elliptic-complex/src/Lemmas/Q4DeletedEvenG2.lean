import Lemmas.Q4Deleted16
import Lemmas.Q4Deleted18
import Lemmas.Q4Deleted20
import Lemmas.Q4Deleted22
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG2 (i : Fin 4) : deletedOK ⟨16+2*i.val,by omega⟩ := by
  fin_cases i
  · exact deleted16
  · exact deleted18
  · exact deleted20
  · exact deleted22
end E6Sp4InstantonComplex.Q4Replay
