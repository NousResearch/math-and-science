import Lemmas.QuartWeightCanonicalFull
import Lemmas.QuartWeightRawDimension
namespace E8E7Sp1InstantonComplex.QuartWeights
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem group_full (f : Nat → Nat) : weighted cF f = weighted freqsF f := by
  simp only [weighted,cF,freqsF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega
end E8E7Sp1InstantonComplex.QuartWeights
