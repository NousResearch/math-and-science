import Lemmas.QuartDelNextMed
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def upper : List (Nat × Nat) := eval% vals (group 63 102)
theorem upperSize : upper.length = 32 ∧ (upper.map Prod.fst).Nodup := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
