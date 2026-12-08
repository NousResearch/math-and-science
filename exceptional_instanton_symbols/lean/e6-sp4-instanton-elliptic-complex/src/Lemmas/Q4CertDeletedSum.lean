import Lemmas.Q4DeletedEvenG0
import Lemmas.Q4DeletedEvenG1
import Lemmas.Q4DeletedEvenG2
import Lemmas.Q4DeletedEvenG3
import Lemmas.Q4DeletedEvenG4
import Lemmas.Q4DeletedEvenG5
import Lemmas.Q4DeletedEvenG6
import Lemmas.Q4DeletedEvenG7
import Lemmas.Q4DeletedAssembly
namespace E6Sp4InstantonComplex
open Q4Replay
attribute [local irreducible] q4Weights q4Matrix deletedOK
theorem q4_deleted_matrix_sum : (∑ w ∈ q4Weights, (q4Matrix true w).rank) = 27204 :=
  deleted_from_groups deletedEvenG0 deletedEvenG1 deletedEvenG2 deletedEvenG3 deletedEvenG4 deletedEvenG5 deletedEvenG6 deletedEvenG7
end E6Sp4InstantonComplex
