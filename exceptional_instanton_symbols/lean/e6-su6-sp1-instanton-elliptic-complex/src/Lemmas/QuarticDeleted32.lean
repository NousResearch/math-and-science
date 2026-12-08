import Lemmas.QuarticDeletedChunk
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
delchunk a32 32 4
delchunk a36 36 4
delchunk a40 40 4
delchunk a44 44 4
delchunk a48 48 4
delchunk a52 52 4
delchunk a56 56 4
delchunk a60 60 4
theorem low32 : claim 32 32 1456 := join (join (join a32 a36) (join a40 a44)) (join (join a48 a52) (join a56 a60))
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
