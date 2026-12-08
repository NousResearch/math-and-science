import Lemmas.QuarticBulkTail
namespace E6Su6Sp1InstantonComplex.FullIndex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
full_seg 192 8 as mid192
full_seg 200 8 as mid200
theorem whole192 : RankSlice.segmentRank 192 16 = 1559 := by rw [show RankSlice.segmentRank 192 16 = RankSlice.segmentRank 192 8 + RankSlice.segmentRank 200 8 by simpa only [Nat.reduceAdd] using RankSlice.seg_split 192 8 8,mid192,mid200]
end E6Su6Sp1InstantonComplex.FullIndex
