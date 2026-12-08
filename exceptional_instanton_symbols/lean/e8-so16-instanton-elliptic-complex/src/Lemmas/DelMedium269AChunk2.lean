import Lemmas.DelMediumParts
namespace E8So16InstantonComplex.DelMedium.D269A
open Sparse QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
def c : List (Row Size) := dmLiteral 7185553 60
theorem h2 : part true (![1,2,2,2,2,3,3,3] : Weight 4) 60 = c := by decide +kernel
end E8So16InstantonComplex.DelMedium.D269A
