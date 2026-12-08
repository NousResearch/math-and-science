import Lemmas.Data
import Lemmas.WedgeCounts
namespace G2So4InstantonObstruction
open WElim
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem wedgeCountFour : count (joinIdx.map (joinVec 4)) = 54 := by decide +kernel
end G2So4InstantonObstruction
