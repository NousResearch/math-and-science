import Lemmas.QuarticBulk32A
import Lemmas.QuarticBulk40
import Lemmas.QuarticBulk48
import Lemmas.QuarticBulk64
import Lemmas.QuarticBulk128
import Lemmas.QuarticBulk160
import Lemmas.QuarticBulk192
import Lemmas.QuarticBulk208
import Lemmas.QuarticBulk224
import Lemmas.QuarticBulk256
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice
set_option maxRecDepth 8192
theorem leftseg : segmentRank 32 144 = 3390 := by
  rw [seg_split 32 8 136,seg_split 40 8 128,seg_split 48 16 112,seg_split 64 64 48,seg_split 128 32 16,mid32a,mid40,mid48,mid64,mid128,whole160]
theorem rightseg : segmentRank 192 321 = 3514 := by
  rw [seg_split 192 16 305,seg_split 208 16 289,seg_split 224 32 257,seg_split 256 128 129,whole192,whole208,mid224,mid256,tail384]
theorem bulk_residual : Module.finrank ℂ C4a = 13808 + Fdim 0 + 2 * (segmentRank 1 31 + segmentRank 176 16) := by
  have h := half_blocks
  have hh : segmentRank 1 512 = segmentRank 1 511 + Fdim 512 := by rw [seg_split 1 511 1]; simp [segmentRank,List.range'_one]
  have he : Fdim 512 = 0 := frank_512
  have hx : segmentRank 1 512 = segmentRank 1 31 + (3390 + (segmentRank 176 16 + 3514)) := by rw [seg_split 1 31 481,seg_split 32 144 337,seg_split 176 16 321,leftseg,rightseg]
  omega
end E6Su6Sp1InstantonComplex.FullIndex
