import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
def b512 : List (Row 816) := candidateBasis765 512
theorem transition512 : space (sequence.take 512) = space b512 := block basis256 b512 sequence 256 256 (by decide +kernel) (by decide +kernel) span256
end E8So16InstantonComplex.Stream
