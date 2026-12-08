import Lemmas.StreamInput00
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
def c01 : List (Row Size) := candidatePart 8 40
theorem part01 : part 8 40 = c01 := by decide +kernel
end E8So16InstantonComplex.Stream
