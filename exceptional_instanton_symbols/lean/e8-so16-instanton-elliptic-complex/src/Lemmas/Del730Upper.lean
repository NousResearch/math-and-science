import Lemmas.Del730Syndrome
namespace E8So16InstantonComplex.Del730
open Sparse
open private combine from Lemmas.StreamLiteralTree
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
private theorem h1 : band 500 600 = true := by decide +kernel
private theorem h2 : band 1100 600 = true := by decide +kernel
private theorem h3 : band 1700 600 = true := by decide +kernel
private theorem h4 : band 2300 600 = true := by decide +kernel
private theorem h5 : band 2900 700 = true := by decide +kernel
lemma upper : Module.finrank ℂ (space cut) ≤ 730 := by
  rw [← countT]; apply syn_bound
  change (cut.drop 0).all _ = true
  apply combine _ _ _ _ band0; apply combine _ _ _ _ h1; apply combine _ _ _ _ h2; apply combine _ _ _ _ h3; apply combine _ _ _ _ h4; apply combine _ _ _ _ h5; decide +kernel
end E8So16InstantonComplex.Del730
