import Lemmas.DelMediumParts
namespace E8So16InstantonComplex.DelMedium.D269B
open Sparse QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
def c : List (Row Size) := dmLiteral 7189650 60
theorem h2 : part true (![2,2,2,2,3,3,3,3] : Weight 4) 60 = c := by decide +kernel
end E8So16InstantonComplex.DelMedium.D269B
