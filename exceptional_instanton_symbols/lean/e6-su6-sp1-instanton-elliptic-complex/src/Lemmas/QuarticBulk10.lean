import Lemmas.QuarticBulkCore
namespace E6Su6Sp1InstantonComplex.FullCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
core_seg 10 5 as core10
example : RankSlice.segmentRank 10 5 = 880 := core10
end E6Su6Sp1InstantonComplex.FullCore
