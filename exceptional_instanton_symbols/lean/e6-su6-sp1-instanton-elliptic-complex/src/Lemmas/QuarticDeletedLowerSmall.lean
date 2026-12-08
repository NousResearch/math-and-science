import Lemmas.QuarticDeletedChunk
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
delchunk a64 64 32
delchunk a96 96 32
delchunk a128 128 8
delchunk a136 136 8
delchunk a144 144 8
delchunk a152 152 8
theorem lowerSmall : claim 64 96 558 := join (join a64 a96) (join (join a128 a136) (join a144 a152))
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
