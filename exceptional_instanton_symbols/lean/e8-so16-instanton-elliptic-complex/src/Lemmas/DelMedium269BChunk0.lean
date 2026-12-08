import Lemmas.DelMediumParts
namespace E8So16InstantonComplex.DelMedium.D269B
open Sparse QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
abbrev w : Weight 4 := ![2,2,2,2,3,3,3,3]
def a : List (Row Size) := dmLiteral 7189650 0
theorem h0 : part true w 0 = a := by decide +kernel
end E8So16InstantonComplex.DelMedium.D269B
