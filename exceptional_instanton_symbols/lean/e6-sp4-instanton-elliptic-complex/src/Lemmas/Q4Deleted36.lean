import Lemmas.Q4DeletedReplay
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxHeartbeats 40000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem deleted36 : deletedOK 36 := by unfold deletedOK; decide +kernel
end E6Sp4InstantonComplex.Q4Replay
