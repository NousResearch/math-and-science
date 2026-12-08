import Lemmas.QuarticBulkResidual33
import Lemmas.QuarticBulk191
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice
set_option maxRecDepth 8192
theorem bulk_residual32 : Module.finrank ℂ C4a = 17048 + Fdim 0 + 2 * segmentRank 1 31 := by
  have h := bulk_residual33
  rw [middle191] at h
  omega
end E6Su6Sp1InstantonComplex.FullIndex
