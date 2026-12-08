import Lemmas.QuartDelHiValues
import Lemmas.QuartDelHi195
import Lemmas.QuartDelHi327
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def clipVals := tags195.map (fun w => (w,195)) ++ tags327.map (fun w => (w,327))
def closedVals := knownBig ++ clipVals
def canonicalClosed := closedVals.map (fun x => (QuartSym.canonFast true x.1,x.2))
lemma closedRank (x : Nat × Nat) (hx : x ∈ closedVals) : valid true x := by
  rcases List.mem_append.mp hx with hk|hc
  · exact knownRank _ hk
  · rcases List.mem_append.mp hc with ha|hb
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha; exact all195 hw
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb; exact all327 hw
attribute [local irreducible] closedVals QuartSym.canonFast QuartSym.canonKey
theorem canonClosed {w n : Nat} (h : (w,n) ∈ canonicalClosed) : QuartSym.blockRank true w = n := by
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  subst w; subst n
  rw [QuartSym.fast_eq,QuartSym.canon_rank]
  exact closedRank _ hx
#eval (canonicalClosed.map Prod.fst).eraseDups.length
#eval (bigValues.filter fun x => !(ext3 ++ clipVals).contains x).length
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
