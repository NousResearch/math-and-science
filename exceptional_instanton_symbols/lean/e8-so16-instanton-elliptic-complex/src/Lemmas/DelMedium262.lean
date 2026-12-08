import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex
private abbrev w : Weight 4 := ![1,1,1,2,2,2,2,3]
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
private theorem checked : quarticAuto true w 262 = some 262 := by decide +kernel
theorem del_medium262 : qRank true (deletedDecode8 6890569) = 262 := by
  have hw : deletedDecode8 6890569 = w := by decide +kernel
  rw [hw]; exact quartic_auto_rank _ _ _ checked
end E8So16InstantonComplex
