import Lemmas.DerivBlockRank
import Lemmas.JordanBlockRank
namespace E6InstantonComplex
theorem reducedAlbertRank : Module.finrank ℝ e6Subspace = 78 := by rw [reducedRankSplit, derivBlockRank, jordanBlockRank]
end E6InstantonComplex
