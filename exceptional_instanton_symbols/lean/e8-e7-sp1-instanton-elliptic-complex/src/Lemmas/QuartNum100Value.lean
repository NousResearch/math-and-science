import Lemmas.QuartNumFull100
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q100
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem len : R.length ≤ 102 := by decide +kernel
private theorem good : Sparse.good (table (unSnap z102)) = true := by decide +kernel
private theorem size : (table (unSnap z102)).size = 100 := by decide +kernel
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 11212362824142)) = 100 := by
  rw [blockEq,MP.same,src]; exact @conclude R 102 100 z102 h102 len good size
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q100
