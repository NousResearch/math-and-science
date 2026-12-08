import Lemmas.QuarticDeletedChunk
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
delchunk c256 256 32
delchunk c288 288 32
delchunk c320 320 32
delchunk c352 352 32
delchunk c384 384 32
delchunk c416 416 32
delchunk c448 448 32
delchunk c480 480 32
delchunk c512 512 32
delchunk c544 544 32
delchunk c576 576 32
delchunk c608 608 32
delchunk c640 640 32
delchunk c672 672 32
delchunk c704 704 32
delchunk c736 736 32
theorem middleRanks : claim 256 512 (26+0+6+78+78+9+0+0+0+0+8+76+90+16+0+23) :=
  join (join (join (join c256 c288) (join c320 c352)) (join (join c384 c416) (join c448 c480))) (join (join (join c512 c544) (join c576 c608)) (join (join c640 c672) (join c704 c736)))
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
