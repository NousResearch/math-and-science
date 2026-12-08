import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 512
private def b1 : List (Row 816) := candidateBasis765 768
theorem part768 : checkpoint b0 (slice 512 256) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
