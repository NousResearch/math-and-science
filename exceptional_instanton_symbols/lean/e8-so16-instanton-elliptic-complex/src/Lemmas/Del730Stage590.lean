import Lemmas.Del730Witness
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
private def a450 : List (Row 816) := del730Basis 450
def b590 : List (Row 816) := del730Basis 590
lemma c590 : checkpoint a450 ((small.drop 450).take 140) = some b590 := by decide +kernel
end E8So16InstantonComplex.Del730
