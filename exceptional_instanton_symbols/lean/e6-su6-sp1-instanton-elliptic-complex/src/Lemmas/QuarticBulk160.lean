import Lemmas.QuarticBulkTail
namespace E6Su6Sp1InstantonComplex.FullIndex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
full_seg 160 8 as mid160
full_seg 168 8 as mid168
theorem whole160 : RankSlice.segmentRank 160 16 = 1135 := by rw [show RankSlice.segmentRank 160 16 = RankSlice.segmentRank 160 8 + RankSlice.segmentRank 168 8 by simpa only [Nat.reduceAdd] using RankSlice.seg_split 160 8 8,mid160,mid168]
end E6Su6Sp1InstantonComplex.FullIndex
