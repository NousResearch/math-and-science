import Lemmas.DeletePairChunk1
import Lemmas.DeletePairChunk2
import Lemmas.DeletePairChunk3
import Lemmas.DeletePairChunk4
import Lemmas.DeletePairChunk5
import Lemmas.DeletePairChunk6
import Lemmas.DeletePairChunk7
namespace F4Sp3Sp1InstantonComplex.DeleteRank
theorem pair_row_spec (g : Fin 24) (a b : Fin 28) (h : a < b) : val (pairRow g) (28*a.val+b.val) = splitEntry g a b := by
  have H : val (pairRow g) (28*a.val+b.val) = clipped g a b := by
    let j : Fin 3 := ⟨g.val%3,Nat.mod_lt _ (by decide)⟩
    have he (k : ℕ) (hk : k + j.val < 24) (he : g.val = k+j.val) : g = (⟨k+j.val,hk⟩ : Fin 24) := Fin.ext he
    have hj : j.val = g.val % 3 := rfl
    rcases (show g.val/3 = 0 ∨ g.val/3 = 1 ∨ g.val/3 = 2 ∨ g.val/3 = 3 ∨ g.val/3 = 4 ∨ g.val/3 = 5 ∨ g.val/3 = 6 ∨ g.val/3 = 7 by omega) with H|H|H|H|H|H|H|H
    · have h' : g = ⟨j.val,by omega⟩ := Fin.ext (show g.val = j.val by omega); rw [h']; exact pair_row_chunk j a b h
    · rw [he 3 (by omega) (by omega)]; exact pair_row_chunk1 j a b h
    · rw [he 6 (by omega) (by omega)]; exact pair_row_chunk2 j a b h
    · rw [he 9 (by omega) (by omega)]; exact pair_row_chunk3 j a b h
    · rw [he 12 (by omega) (by omega)]; exact pair_row_chunk4 j a b h
    · rw [he 15 (by omega) (by omega)]; exact pair_row_chunk5 j a b h
    · rw [he 18 (by omega) (by omega)]; exact pair_row_chunk6 j a b h
    · rw [he 21 (by omega) (by omega)]; exact pair_row_chunk7 j a b h
  rw [H,clipped]; split
  · exact (fastSplitEntry_spec ..).symm
  · exact ((weight_pair_cert g a b h).1.resolve_right (by assumption)).symm
end F4Sp3Sp1InstantonComplex.DeleteRank
