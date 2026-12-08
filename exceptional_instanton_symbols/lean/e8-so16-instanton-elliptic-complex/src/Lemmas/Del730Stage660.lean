import Lemmas.Del730Basis660
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
lemma c660 : checkpoint b590 ((small.drop 590).take 70) = some b660 := by decide +kernel
end E8So16InstantonComplex.Del730
