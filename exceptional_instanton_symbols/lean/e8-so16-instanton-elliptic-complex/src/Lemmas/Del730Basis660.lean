import Lemmas.Del730Stage590
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
def b660 : List (Row 816) := del730Basis 660
lemma b660_count : b660.length = 660 := by decide +kernel
end E8So16InstantonComplex.Del730
