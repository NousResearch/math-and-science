import Lemmas.DelMedium268Solved
import Lemmas.DelMediumSound
namespace E8So16InstantonComplex
open DelMedium DelMedium.D268
theorem del_medium268 : qRank true (deletedDecode8 7152777) = 268 := by
  have hw : deletedDecode8 7152777 = D268.w := by decide +kernel
  rw [hw]; exact solve_rank _ _ _ D268.input _ _ D268.solved
end E8So16InstantonComplex
