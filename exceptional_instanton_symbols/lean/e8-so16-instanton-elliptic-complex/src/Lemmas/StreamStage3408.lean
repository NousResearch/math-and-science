import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 3280
private def b1 : List (Row 816) := candidateBasis765 3408
theorem part3408 : checkpoint b0 (slice 3280 128) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
