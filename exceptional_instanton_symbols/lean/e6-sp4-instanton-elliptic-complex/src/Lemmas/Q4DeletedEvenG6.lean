import Lemmas.Q4SparseG6B48
import Lemmas.Q4SparseG6B50
import Lemmas.Q4SparseG6B52
import Lemmas.Q4SparseG6B54
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] deletedOK
theorem deletedEvenG6 (i : Fin 4) : deletedOK ⟨48+2*i.val,by omega⟩ := by
  fin_cases i
  · exact Lane.B48.closed
  · exact Lane.B50.closed
  · exact Lane.B52.closed
  · exact Lane.B54.closed
end E6Sp4InstantonComplex.Q4Replay
