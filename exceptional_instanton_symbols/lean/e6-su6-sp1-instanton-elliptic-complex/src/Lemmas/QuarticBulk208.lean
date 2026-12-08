import Lemmas.QuarticBulkTail
namespace E6Su6Sp1InstantonComplex.FullIndex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
full_seg 208 8 as mid208
full_seg 216 8 as mid216
theorem whole208 : RankSlice.segmentRank 208 16 = 1080 := by rw [show RankSlice.segmentRank 208 16 = RankSlice.segmentRank 208 8 + RankSlice.segmentRank 216 8 by simpa only [Nat.reduceAdd] using RankSlice.seg_split 208 8 8,mid208,mid216]
end E6Su6Sp1InstantonComplex.FullIndex
