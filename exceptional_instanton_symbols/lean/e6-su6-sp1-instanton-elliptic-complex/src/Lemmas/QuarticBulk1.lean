import Lemmas.QuarticBulkCore
namespace E6Su6Sp1InstantonComplex.FullCore
open FullIndex RankSlice
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
core_seg 1 4 as core1
example : RankSlice.segmentRank 1 4 = 777 := core1
end E6Su6Sp1InstantonComplex.FullCore
