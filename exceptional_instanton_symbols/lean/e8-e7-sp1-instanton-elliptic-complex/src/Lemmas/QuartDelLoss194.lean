import Lemmas.QuartDelHiFromLoss
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
theorem m1 : valid true (13478023152012,194) := by lossRank 13478023152012 13761490858248 194 1 195 509 Next195.fullRank
theorem m2 : valid true (13482317988112,194) := by lossRank 13482317988112 13761490858248 194 1 195 509 Next195.fullRank
theorem m3 : valid true (13548820842830,194) := by lossRank 13548820842830 13411386079694 194 1 195 509 Q195.fullRank
def loss194s : List Nat := [13411520297294,13478023152012,13482317988112,13548820842830]
theorem rank194s {w : Nat} (h : w ∈ loss194s) : valid true (w,194) := by
  simp only [loss194s,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl
  · exact loss194a
  · exact m1
  · exact m2
  · exact m3
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
