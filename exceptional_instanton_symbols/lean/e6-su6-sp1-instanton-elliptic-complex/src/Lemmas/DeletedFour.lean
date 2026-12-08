import Lemmas.QuarticDeletedZero
import Lemmas.QuarticDeleted1
import Lemmas.QuarticDeleted8
import Lemmas.QuarticDeleted16
import Lemmas.QuarticDeleted24
import Lemmas.QuarticDeleted32
import Lemmas.QuarticDeletedLowerSmall
import Lemmas.QuarticDeleted160
import Lemmas.QuarticDeleted192
import Lemmas.QuarticDeletedRange
import Lemmas.QuarticDeletedMiddle
import Lemmas.QuarticDeletedOuter
import Lemmas.QuarticDeleted800
import Lemmas.QuarticDeleted832
import Lemmas.QuarticDeletedUpperSmall
import Lemmas.QuarticDeleted992
import Lemmas.QuarticDeleted1008
import Lemmas.QuarticDeleted1016

namespace E6Su6Sp1InstantonComplex
open RankSlice RankSlice.DeletedCert

set_option maxRecDepth 8192 in
theorem deleted_four : Module.finrank ℂ (C4a.map (erase 0)) = 25933 := by
  have low : claim 0 256 12835 :=
    join (join (join weightZero low1) (join low8 (join low16 low24)))
      (join (join low32 lowerSmall) (join low160 (join low192 edge224)))
  have high : claim 768 256 12688 :=
    join (join (join high768 high800) (join high832 high864))
      (join (join upperSmall high992) (join high1008 high1016))
  have total : claim 0 1024 25933 := join (join low middleRanks) high
  change Module.finrank ℂ (target true) = _
  rw [fine_total, List.range_eq_range']
  exact total

end E6Su6Sp1InstantonComplex
