import Lemmas.DiagonalSpectrumOfBlocks
import Lemmas.DiagonalCertificates
import Lemmas.WedgeFrameProjector

namespace F4InstantonComplex

theorem diagonal_spectrum (s t : ℝ) :
    (diagV s t ≠ 0 → Module.finrank ℝ (LinearMap.range (d2 (diagV s t))) = 248) ∧
    ∀ μ, IsValue (diagV s t) μ → μ ≠ 0 → μ ∈ diagCandidates s t :=
  diagonal_spectrum_of_blocks s t (block_certificate s t) frame_three

end F4InstantonComplex
