import Lemmas.CubicTotalsSix
import Lemmas.CubicOrbitCentralFull
import Lemmas.CubicOrbitRemaining
namespace E8So16InstantonComplex
theorem ranks_three : blockTotal 3 false = 15232 ∧ blockTotal 3 true = 15112 :=
  c3_six_suffice c3_central_full c3_central_deleted c3_central_two c3_central_four c3_central_six c3_central_eight
end E8So16InstantonComplex
