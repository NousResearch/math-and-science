import Lemmas.QuartDelHiFromLoss
import Lemmas.QuartDelHi188A
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
theorem e1 : valid true (13482318119180,188) := by lossRank 13482318119180 13761490858248 188 7 195 509 Next195.fullRank
theorem e2 : valid true (13548825037130,188) := by lossRank 13548825037130 13411386079694 188 7 195 509 Q195.fullRank
theorem e3 : valid true (13548959250638,188) := by lossRank 13548959250638 13411386079694 188 7 195 509 Q195.fullRank
def loss188s : List Nat := [13415815264586,13482318119180,13548825037130,13548959250638]
theorem rank188s {w : Nat} (h : w ∈ loss188s) : valid true (w,188) := by
  simp only [loss188s,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl
  · exact high188a
  · exact e1
  · exact e2
  · exact e3
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
