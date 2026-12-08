import Lemmas.Del730Witness
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
def b730 : List (Row 816) := del730Basis 730
lemma b730_count : b730.length = 730 := by decide +kernel
end E8So16InstantonComplex.Del730
