import Lemmas.DiagonalPencilDegree
import Lemmas.DiagonalDegreeSamples
namespace F4InstantonComplex
theorem block_of_seven (h : Fin 32) (hz : ∀ k : Fin 7, blockTest 1 (k.val : ℝ) h) (s t : ℝ) : blockTest s t h := block_of_degree_samples h (pencil_entry_deg h) hz s t
end F4InstantonComplex
