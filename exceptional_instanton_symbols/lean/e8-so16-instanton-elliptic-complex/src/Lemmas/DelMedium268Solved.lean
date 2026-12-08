import Lemmas.DelMedium268Input
import Lemmas.DelMediumRecipe
namespace E8So16InstantonComplex.DelMedium.D268
open QuarticSparse
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
def recipe : C := dmRecipe 7152777
theorem solved : solve (a++b++c++d) recipe = some 268 := by decide +kernel
end E8So16InstantonComplex.DelMedium.D268
