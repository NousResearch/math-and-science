import Lemmas.StreamStageContinue
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
def start3536 : List (Row 816) := candidateBasis765 3536
def mid3600 : List (Row 816) := candidateBasis765 3600
theorem strong3600 : strongCheck start3536 (slice 3536 64) = some (buildBasis mid3600).toList := by decide +kernel
end E8So16InstantonComplex.Stream
