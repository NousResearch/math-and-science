import Lemmas.QuarticDeletedChunk
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
delchunk h896 896 32
delchunk h928 928 32
delchunk h960 960 8
delchunk h968 968 8
delchunk h976 976 4
delchunk h980 980 4
delchunk h984 984 4
delchunk h988 988 4
theorem upperSmall : claim 896 96 1216 := join (join h896 h928) (join (join h960 h968) (join (join h976 h980) (join h984 h988)))
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
