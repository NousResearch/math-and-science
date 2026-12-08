import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 3664
private def b1 : List (Row 816) := candidateBasis765 3776
theorem part3776 : checkpoint b0 (slice 3664 112) = some b1 := by decide +kernel
end E8So16InstantonComplex.Stream
