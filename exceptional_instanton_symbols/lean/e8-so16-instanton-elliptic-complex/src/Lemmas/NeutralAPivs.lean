import Lemmas.NeutralAPiv0
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
theorem pivA1 : pivA 160 160 := by decide +kernel
theorem pivA2 : pivA 320 160 := by decide +kernel
theorem pivA3 : pivA 480 160 := by decide +kernel
theorem pivDone : bankA.items.all (pivotOK 0 freeA bankA) := by change (bankA.items.drop 0).all _ = true; apply slice_all _ _ _ _ pivA0; apply slice_all _ _ _ _ pivA1; apply slice_all _ _ _ _ pivA2; apply slice_all _ _ _ _ pivA3; decide +kernel
end E8So16InstantonComplex.Neutral
