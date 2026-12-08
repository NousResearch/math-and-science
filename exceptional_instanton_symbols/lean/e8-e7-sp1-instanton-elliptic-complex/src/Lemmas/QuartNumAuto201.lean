import Lemmas.QuartNumAutoA
import Lemmas.QuartNumAutoB
import Lemmas.QuartNumAutoC
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
lemma slab (l : List (Nat × Nat)) {i s : Nat} (hi : i<l.length) (hs : 0<s) : l[i] ∈ (l.drop (s*(i/s))).take s := by
  apply List.mem_iff_getElem.mpr; refine ⟨i%s,?_,?_⟩
  · simp; have e := Nat.div_add_mod i s; have h := Nat.mod_lt i hs; omega
  · simp [Nat.div_add_mod]
lemma smallRanks {w n : Nat} (h : (w,n) ∈ small) : Module.finrank ℂ (Sparse.space (quartBlock true w)) = n := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have rule (k : Fin 21) : (band k.val).all (MP.test true) = true := by
    by_cases h0 : k.val < 7
    · exact partA ⟨k.val,h0⟩
    by_cases h1 : k.val < 14
    · simpa [show 7+(k.val-7)=k.val by omega] using partB ⟨k.val-7,by omega⟩
    · simpa [show 14+(k.val-14)=k.val by omega] using partC ⟨k.val-14,by omega⟩
  have le := separated.1
  apply MP.of_all (rule ⟨i/10,by omega⟩)
  exact he ▸ slab small hi (by decide : 0<10)
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
