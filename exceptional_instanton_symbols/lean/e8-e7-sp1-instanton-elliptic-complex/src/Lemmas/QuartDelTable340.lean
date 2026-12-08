import Lemmas.QuartDelHiTable
import Lemmas.QuartDelLoss194
import Lemmas.QuartDelLoss188
import Lemmas.QuartDelLoss326
import Lemmas.QuartDelLoss320
import Lemmas.QuartDelLoss292
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def bandVals (l : List Nat) (n : Nat) := l.map (fun w => (w,n))
lemma bandProof {l n} (h : ∀ {w}, w ∈ l → valid true (w,n)) {x : Nat × Nat} (hx : x ∈ bandVals l n) : valid true x := by obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx; exact h hw
def viaLoss := bandVals loss194s 194 ++ bandVals loss188s 188 ++ bandVals loss326s 326 ++ bandVals loss320s 320 ++ bandVals loss292s 292
def ranks340 := closedVals ++ viaLoss
def canonical340 := ranks340.map (fun x => (QuartSym.canonFast true x.1,x.2))
lemma proof340 (x : Nat × Nat) (hx : x ∈ ranks340) : valid true x := by
  rcases List.mem_append.mp hx with h|hl
  · exact closedRank _ h
  · simp only [viaLoss,List.mem_append] at hl
    rcases hl with (((h|h)|h)|h)|h
    · exact bandProof rank194s h
    · exact bandProof rank188s h
    · exact bandProof rank326s h
    · exact bandProof rank320s h
    · exact bandProof rank292s h
attribute [local irreducible] ranks340 QuartSym.canonFast QuartSym.canonKey
theorem canon340 {w n : Nat} (h : (w,n) ∈ canonical340) : QuartSym.blockRank true w = n := by
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp h; obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  subst w; subst n; rw [QuartSym.fast_eq,QuartSym.canon_rank]; exact proof340 _ hx
#eval (canonical340.map Prod.fst).eraseDups.length
#eval bigValues.filter fun x => !(ranks340.contains x)
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
