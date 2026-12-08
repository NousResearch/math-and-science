import Lemmas.QuarticBulkResidual32
import Lemmas.QuarticBulkCentral
import Lemmas.QuarticBulk1
import Lemmas.QuarticBulk5
import Lemmas.QuarticBulk10
import Lemmas.QuarticBulk20

namespace E6Su6Sp1InstantonComplex.FullCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
core_seg 15 5 as core15
#check core15
end E6Su6Sp1InstantonComplex.FullCore

namespace E6Su6Sp1InstantonComplex
open RankSlice FullIndex FullCore
set_option maxRecDepth 8192 in
theorem full_four : Module.finrank ℂ C4a = 27375 := by
  rw [bulk_residual32, central0, seg_split 1 4 27, core1,
    seg_split 5 5 22, core5, seg_split 10 5 17, core10,
    seg_split 15 5 12, core15, seg_split 20 8 4, core20, core28]
end E6Su6Sp1InstantonComplex
