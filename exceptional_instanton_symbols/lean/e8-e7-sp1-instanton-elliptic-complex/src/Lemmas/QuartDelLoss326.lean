import Lemmas.QuartDelHiFromLoss
import Lemmas.QuartDelHi327
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem t0 : valid true (11283294728592,326) := by lossRank 11283294728592 11558172635528 326 1 327 509 Next327B.fullRank
private theorem t1 : valid true (11349797583310,326) := by lossRank 11349797583310 11491669780810 326 1 327 509 Next327A.fullRank
private theorem t2 : valid true (15747982506314,326) := by lossRank 15747982506314 11491669780810 326 1 327 4093 Next327A.fullRank
private theorem t3 : valid true (15818780197132,326) := by lossRank 15818780197132 11558172635528 326 1 327 4093 Next327B.fullRank
def loss326s : List Nat := [11283294728592,11349797583310,15747982506314,15818780197132]
theorem rank326s {w : Nat} (h : w ∈ loss326s) : valid true (w,326) := by
  simp only [loss326s,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl
  · exact t0
  · exact t1
  · exact t2
  · exact t3
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
