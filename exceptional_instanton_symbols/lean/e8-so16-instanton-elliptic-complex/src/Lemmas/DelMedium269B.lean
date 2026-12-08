import Lemmas.DelMedium269BRecipe
namespace E8So16InstantonComplex
open DelMedium DelMedium.D269B QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
private theorem checked : solve (a++b++c++d) D269B.recipe = some 269 := by decide +kernel
theorem del_medium269b : qRank true (deletedDecode8 7189650) = 269 := by
  have hw : deletedDecode8 7189650 = D269B.w := by decide +kernel
  rw [hw]; apply solve_rank true D269B.w (a++b++c++d) _ D269B.recipe 269 checked
  rw [parts,h0,h1,h2,h3]
end E8So16InstantonComplex
