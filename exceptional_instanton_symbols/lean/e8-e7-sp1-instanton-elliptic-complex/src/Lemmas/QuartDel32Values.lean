import Lemmas.QuartDel32A
import Lemmas.QuartDel32B
import Lemmas.QuartDel32C
import Lemmas.QuartDel32D
import Lemmas.QuartDelNextCanon
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
attribute [local irreducible] upper medAll QuartSym.canonFast QuartSym.canonKey
lemma eachUpper (i : Fin 32) : valid true (ent i.val) := by
  by_cases a : i.val < 8
  · exact upA ⟨i.val,a⟩
  by_cases b : i.val < 16
  · simpa only [show 8+(i.val-8)=i.val by omega] using upB ⟨i.val-8,by omega⟩
  by_cases c : i.val < 24
  · simpa only [show 16+(i.val-16)=i.val by omega] using upC ⟨i.val-16,by omega⟩
  · simpa only [show 24+(i.val-24)=i.val by omega] using upD ⟨i.val-24,by omega⟩
theorem upperRanks (x : Nat × Nat) (hx : x ∈ upper) : valid true x := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hx
  have j32 : j < 32 := upperSize.1 ▸ hj
  simpa only [ent,getElem!_pos, hj, e] using eachUpper ⟨j,j32⟩
def through102 := medAll ++ upper
def canonical102 := through102.map (fun x => (QuartSym.canonFast true x.1,x.2))
theorem canon102 {w n : Nat} (h : (w,n) ∈ canonical102) : QuartSym.blockRank true w = n := by
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  subst w; subst n
  rw [QuartSym.fast_eq,QuartSym.canon_rank]
  rcases List.mem_append.mp hx with hm|hu
  · exact medValues (a,b) hm
  · exact upperRanks (a,b) hu
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
