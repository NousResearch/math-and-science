import Lemmas.QuartDelHiFromLoss
import Lemmas.QuartDelHi327
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem t0 : valid true (11283294732684,320) := by lossRank 11283294732684 11558172635528 320 7 327 509 Next327B.fullRank
private theorem t1 : valid true (11349801777486,320) := by lossRank 11349801777486 11491669780810 320 7 327 509 Next327A.fullRank
private theorem t2 : valid true (11420733681936,320) := by lossRank 11420733681936 11558172635528 320 7 327 509 Next327B.fullRank
def loss320s : List Nat := [11283294732684,11349801777486,11420733681936]
theorem rank320s {w : Nat} (h : w ∈ loss320s) : valid true (w,320) := by
  simp only [loss320s,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl
  · exact t0
  · exact t1
  · exact t2
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
