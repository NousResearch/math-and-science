import Lemmas.QuarticBulkAssembly
import Lemmas.QuarticBulk176
import Lemmas.QuarticBulk184
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice
theorem bulk_residual33 : Module.finrank ℂ C4a = 16734 + Fdim 0 + 2 * (segmentRank 1 31 + Fdim 191) := by
  have h := bulk_residual
  have j : segmentRank 176 16 = 753 + (710 + Fdim 191) := by
    rw [seg_split 176 8 8,seg_split 184 7 1,mid176,mid184b]; simp [segmentRank,List.range'_one]
  omega
end E6Su6Sp1InstantonComplex.FullIndex
