import Lemmas.StreamStage3600
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
def end3664 : List (Row 816) := candidateBasis765 3664
theorem right3664 : checkpoint mid3600 (slice 3600 64) = some end3664 := by decide +kernel
end E8So16InstantonComplex.Stream
