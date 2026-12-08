import Lemmas.Del730Witness
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
def b450 : List (Row 816) := del730Basis 450
private theorem ch450 : checkpoint b250 ((small.drop 250).take 200) = some b450 := by decide +kernel
lemma s450 : space (small.take 450) = space b450 := block _ _ _ 250 200 ch450 (by decide +kernel) initial
end E8So16InstantonComplex.Del730
