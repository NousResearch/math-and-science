import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 768
private def b1 : List (Row 816) := candidateBasis765 1024
theorem part1024 : checkpoint b0 (slice 768 256) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
