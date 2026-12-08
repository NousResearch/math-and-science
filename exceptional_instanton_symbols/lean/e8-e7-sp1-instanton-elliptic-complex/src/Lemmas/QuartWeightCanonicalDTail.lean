import Lemmas.QuartWeightCanonicalFull
namespace E8E7Sp1InstantonComplex.QuartWeights
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma cDend : (tableD.map (ct true)).drop 536 = cD.drop 536 := by rw [←List.map_drop]; decide +kernel
check_canon_slices tableD vs cD using true from 368 to 536 stride 6 via cDend as delCert368
end E8E7Sp1InstantonComplex.QuartWeights
