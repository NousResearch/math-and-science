import Lemmas.QuartDel32Values
import Lemmas.QuartDelHi160B
import Lemmas.QuartDelHi188A
import Lemmas.QuartDelHiData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def ext3 : List (Nat × Nat) := [(13553254217930,160),(13619757072648,160),(13415815264586,188)]
def knownBig := through102 ++ ext3
lemma knownRank (x : Nat × Nat) (hx : x ∈ knownBig) : valid true x := by
  rcases List.mem_append.mp hx with ht|hh
  · rcases List.mem_append.mp ht with hm|hu
    · exact medValues x hm
    · exact upperRanks x hu
  · simp only [ext3,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl
    · exact high160a
    · exact high160b
    · exact high188a
def canonicalKnown := knownBig.map (fun x => (QuartSym.canonFast true x.1,x.2))
attribute [local irreducible] knownBig through102 ext3 QuartSym.canonFast QuartSym.canonKey
theorem canonKnown {w n : Nat} (h : (w,n) ∈ canonicalKnown) : QuartSym.blockRank true w = n := by
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  subst w; subst n
  rw [QuartSym.fast_eq,QuartSym.canon_rank]
  exact knownRank _ hx
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
