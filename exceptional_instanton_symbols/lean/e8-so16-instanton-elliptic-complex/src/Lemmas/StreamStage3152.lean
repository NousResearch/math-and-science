import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 2928
private def b1 : List (Row 816) := candidateBasis765 3152
theorem part3152 : checkpoint b0 (slice 2928 224) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
