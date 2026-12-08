import Lemmas.QuartNum195D
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q195
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem len : R.length ≤ 204 := by decide +kernel
private theorem good : Sparse.good (table (unSnap z204)) = true := by decide +kernel
private theorem size : (table (unSnap z204)).size = 195 := by decide +kernel
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 13411386079694)) = 195 := by
  rw [blockEq,MP.same,src]; exact @conclude R 204 195 z204 h204 len good size
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q195
