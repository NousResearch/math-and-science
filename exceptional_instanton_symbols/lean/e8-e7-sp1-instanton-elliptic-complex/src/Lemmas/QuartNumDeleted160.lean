import Lemmas.QuartNumDeletedLo
import Lemmas.QuartNumDeletedHi
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
theorem singleRanks (i : Fin 160) : Module.finrank ℂ (Sparse.space (quartBlock true (singleWeight i.val))) = 1 := by
  have pieces (k : Fin 16) : (singles k.val).all (test true) = true := by
    by_cases h : k.val < 8
    · exact lo ⟨k.val,h⟩
    · have h' := hi ⟨k.val-8,by omega⟩; simpa [show 8+(k.val-8)=k.val by omega] using h'
  let k : Fin 16 := ⟨i.val/10,by omega⟩
  apply of_all (pieces k)
  exact List.mem_map.mpr ⟨i.val%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by simp [k,Nat.div_add_mod]⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
