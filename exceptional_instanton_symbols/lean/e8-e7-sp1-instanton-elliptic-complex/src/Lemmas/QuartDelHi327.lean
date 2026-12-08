import Lemmas.QuartDelHiClip
import Lemmas.QuartFullNext327RankA
import Lemmas.QuartFullNext327B
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
macro "cl327" w:num a:num h:term:max : tactic => `(tactic| exact byClip (w:=$w) (a:=$a) (n:=327) (p:=509) (ids:=eval% Large.selected true $w 509) (q:=eval% Large.matrix true $w 509 327) $h (by decide +kernel) (by decide +kernel))
private theorem b0 : valid true (15681341239696,327) := by cl327 15681341239696 11558172635528 Next327B.fullRank
private theorem b1 : valid true (15681341243788,327) := by cl327 15681341243788 11558172635528 Next327B.fullRank
private theorem b2 : valid true (15747844094414,327) := by cl327 15747844094414 11491669780810 Next327A.fullRank
private theorem b3 : valid true (15747848288590,327) := by cl327 15747848288590 11491669780810 Next327A.fullRank
private theorem b4 : valid true (15818780193040,327) := by cl327 15818780193040 11558172635528 Next327B.fullRank
def tags327 : List Nat := [15681341239696,15681341243788,15747844094414,15747848288590,15818780193040]
theorem all327 {w : Nat} (h : w ∈ tags327) : valid true (w,327) := by
  simp only [tags327,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
