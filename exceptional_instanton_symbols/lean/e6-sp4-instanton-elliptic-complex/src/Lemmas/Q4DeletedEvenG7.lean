import Lemmas.Q4R9Del56
import Lemmas.Q4R9Del58
import Lemmas.Q4R9Del60
import Lemmas.Q4R9Del62
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG7 (i : Fin 4) : deletedOK ⟨56+2*i.val,by omega⟩ := by
  fin_cases i
  · exact r9del56
  · exact r9del58
  · exact r9del60
  · exact r9del62
end E6Sp4InstantonComplex.Q4Replay
