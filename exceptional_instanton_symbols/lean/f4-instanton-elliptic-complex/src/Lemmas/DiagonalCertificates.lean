import Lemmas.DiagonalInterpolation
import Lemmas.DiagonalDiscrete
namespace F4InstantonComplex
theorem block_certificate (s t : ℝ) (h : Fin 32) : blockTest s t h := block_of_seven h (block_discrete h) s t
end F4InstantonComplex
