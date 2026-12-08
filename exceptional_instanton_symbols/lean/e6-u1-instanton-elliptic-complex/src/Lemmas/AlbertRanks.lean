import Lemmas.KahlerTrace
import Lemmas.ReducedAlbertRank
namespace E6InstantonComplex
theorem albertRanks : Module.finrank ℝ e6Subspace = 78 ∧ Module.finrank ℝ e6u1Subspace = 79 := by
  refine ⟨reducedAlbertRank, ?_⟩
  unfold e6u1Subspace
  rw [Submodule.finrank_sup_span_singleton kahlerNotInE6, reducedAlbertRank]
end E6InstantonComplex
