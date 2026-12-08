import Lemmas.Data
import Lemmas.WedgeCountBase
import Lemmas.WedgeCountZero
import Lemmas.WedgeCountFour
namespace G2So4InstantonObstruction
open WElim
theorem wedgeRanks : Module.finrank ℝ W3 = 40 ∧ Module.finrank ℝ ↥(W3 ⊔ LinearMap.range (wedge1 (k := 2) (stdBasis 0))) = 55 ∧ Module.finrank ℝ ↥(W3 ⊔ LinearMap.range (wedge1 (k := 2) (stdBasis 4))) = 54 :=
  ⟨toCounts.1.trans wedgeCountBase, (toCounts.2 0).trans wedgeCountZero, (toCounts.2 4).trans wedgeCountFour⟩
end G2So4InstantonObstruction
