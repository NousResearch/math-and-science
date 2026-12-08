import Lemmas.QuartDelNextMed
import Lemmas.QuartSymFast
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option Elab.async false
attribute [local irreducible] deletedVals med QuartSym.canonFast QuartSym.canonKey
def medAll := deletedVals ++ med
theorem medValues (x : Nat × Nat) (hx : x ∈ medAll) : valid true x := by
  change x ∈ deletedVals ++ med at hx
  rcases List.mem_append.mp hx with h|h
  · exact delPart _ h
  · rcases x with ⟨w,n⟩; exact medRanks h
def canonValues := medAll.map (fun x => (QuartSym.canonFast true x.1,x.2))
theorem canonMedValues {w n : Nat} (h : (w,n) ∈ canonValues) : QuartSym.blockRank true w = n := by
  change (w,n) ∈ medAll.map (fun x => (QuartSym.canonFast true x.1,x.2)) at h
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  subst w; subst n
  rw [QuartSym.fast_eq,QuartSym.canon_rank]
  exact medValues (a,b) hx
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
