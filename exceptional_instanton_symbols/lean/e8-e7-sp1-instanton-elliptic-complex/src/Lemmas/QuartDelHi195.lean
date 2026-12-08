import Lemmas.QuartDelHiClip
import Lemmas.QuartFullNext195
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
macro "clipRank" w:num a:num n:num p:num h:term:max : tactic => `(tactic| exact byClip (w:=$w) (a:=$a) (n:=$n) (p:=$p) (ids:=eval% Large.selected true $w $p) (q:=eval% Large.matrix true $w $p $n) $h (by decide +kernel) (by decide +kernel))
private theorem a1 : valid true (13478023016976,195) := by clipRank 13478023016976 13761490858248 195 509 Next195.fullRank
private theorem a2 : valid true (13478023020944,195) := by clipRank 13478023020944 13761490858248 195 509 Next195.fullRank
private theorem a3 : valid true (13548820707794,195) := by clip195 13548820707794
private theorem a4 : valid true (13548820711886,195) := by clip195 13548820711886
private theorem a5 : valid true (13548820838738,195) := by clip195 13548820838738
def tags195 : List Nat := [13411386079694,13478023016976,13478023020944,13548820707794,13548820711886,13548820838738]
theorem all195 {w : Nat} (h : w ∈ tags195) : valid true (w,195) := by
  simp only [tags195,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact clipA
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
