import Lemmas.DelMedium269AChunk0
import Lemmas.DelMedium269AChunk1
import Lemmas.DelMedium269AChunk2
import Lemmas.DelMedium269AChunk3
import Lemmas.DelMediumSound
namespace E8So16InstantonComplex
open DelMedium DelMedium.D269A QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
private def recipe269a : C := dmRecipe 7185553
private theorem checked : solve (a++b++c++d) recipe269a = some 269 := by decide +kernel
theorem del_medium269a : qRank true (deletedDecode8 7185553) = 269 := by
  have hw : deletedDecode8 7185553 = D269A.w := by decide +kernel
  rw [hw]; apply solve_rank true D269A.w (a++b++c++d) _ recipe269a 269 checked
  rw [parts,h0,h1,h2,h3]
end E8So16InstantonComplex
