import Lemmas.QuarticBulkCore
namespace E6Su6Sp1InstantonComplex.FullCore
open FullIndex RankSlice Lean Elab Command
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
core_seg 20 8 as core20
example : RankSlice.segmentRank 20 8 = 1068 := core20
end E6Su6Sp1InstantonComplex.FullCore
