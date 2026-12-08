import Lemmas.NeutralAPivs
import Lemmas.NeutralAEraseFirst
import Lemmas.NeutralAEraseLast
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
private theorem hea : (erased 0).all (fun k => red bankA 816 817 (getR k) == some []) := by
  change ((erased 0).drop 0).all _ = true
  apply slice_all _ _ _ _ ea0; apply slice_all _ _ _ _ ea1; apply slice_all _ _ _ _ ea2; apply slice_all _ _ _ _ ea3
  apply slice_all _ _ _ _ ea4; apply slice_all _ _ _ _ ea5; apply slice_all _ _ _ _ ea6; apply slice_all _ _ _ _ ea7; decide +kernel
theorem cap_thirtyfive : qRank false W ≤ axisRank a W + 35 := by
  exact loss_of_lifts 0 freeA bankA (List.all_eq_true.mp pivDone) (fun k hk => beq_iff_eq.mp (List.all_eq_true.mp hea k hk))
end E8So16InstantonComplex.Neutral
