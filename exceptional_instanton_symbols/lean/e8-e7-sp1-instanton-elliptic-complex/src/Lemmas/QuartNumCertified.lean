import Lemmas.QuartNum195Value
import Lemmas.QuartNum100Value
import Lemmas.QuartNumModel
import Lemmas.QuartNumDeleted160
import Lemmas.QuartNumDelFour
import Lemmas.QuartNumAuto201
namespace E8E7Sp1InstantonComplex.Replay.QuartNum
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option Elab.async false
def fullVals := MP.smallfull ++ MP.m5 ++ MP.m4 ++ [(11491669911878,100),(11212362824142,100),(13411386079694,195)]
def singleVals := (List.range 160).map fun i => (MP.singleWeight i,1)
def deletedVals := singleVals ++ LowDel.small ++ (MP.smallfull ++ MP.md5) ++ MP.m4 ++ [(11491669911878,66)]
def certified (d : Bool) := if d then deletedVals else fullVals
abbrev valid (d : Bool) (x : Nat × Nat) := Module.finrank ℂ (Sparse.space (quartBlock d x.1)) = x.2
lemma fullPart (x : Nat × Nat) (h : x ∈ fullVals) : valid false x := by
  simp only [fullVals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((h|h)|h)|(rfl|rfl|rfl)
  · exact MP.full24 h
  · exact MP.medium29.1 _ h
  · exact MP.fullFour h
  · exact model_sample.1
  · exact Q100.fullRank
  · exact Q195.fullRank
lemma delPart (x : Nat × Nat) (h : x ∈ deletedVals) : valid true x := by
  simp only [deletedVals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (((h|h)|(h|h))|h)|rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact MP.singleRanks ⟨i,List.mem_range.mp hi⟩
  · exact LowDel.smallRanks h
  · exact MP.medium29.2 x (List.mem_append_left _ h)
  · exact MP.medium29.2 x (List.mem_append_right _ h)
  · exact MP.delFour h
  · exact model_sample.2
theorem ranks (d : Bool) (x : Nat × Nat) (h : x ∈ certified d) : valid d x := by cases d; exact fullPart x h; exact delPart x h
end E8E7Sp1InstantonComplex.Replay.QuartNum
