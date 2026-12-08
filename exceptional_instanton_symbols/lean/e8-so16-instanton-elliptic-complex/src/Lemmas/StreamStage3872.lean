import Lemmas.StreamStage0
namespace E8So16InstantonComplex.Stream
open Sparse
set_option maxHeartbeats 22000000
set_option maxRecDepth 30000
private def b0 : List (Row 816) := candidateBasis765 3776
def basis3872 : List (Row 816) := candidateBasis765 3872
theorem part3872 : checkpoint b0 (slice 3776 96) = some basis3872 := by decide +kernel
theorem final_basis_rank : Module.finrank ℂ (space basis3872) = 765 :=
  (echelon_rank 0 basis3872 (by decide +kernel)).trans (by decide +kernel)
theorem take_all : sequence.take 3872 = sequence := List.take_of_length_le (by decide +kernel)
end E8So16InstantonComplex.Stream
