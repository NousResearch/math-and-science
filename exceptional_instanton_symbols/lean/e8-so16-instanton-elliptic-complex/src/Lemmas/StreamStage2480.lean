import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 2256
private def b1 : List (Row 816) := candidateBasis765 2480
theorem part2480 : checkpoint b0 (slice 2256 224) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
