import Lemmas.QuarticBulk191
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
private def ds := eval% ((inds 0).map colCode).toArray
private theorem hd : ds.toList = (inds 0).map colCode := by decide +kernel
theorem central0 : Fdim 0 = 281 := ranked_ids hd (by decide +kernel)
end E6Su6Sp1InstantonComplex.FullIndex
