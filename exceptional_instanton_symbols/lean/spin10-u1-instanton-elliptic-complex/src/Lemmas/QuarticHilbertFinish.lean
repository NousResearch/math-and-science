import Lemmas.SplitTwoNumeric
import Lemmas.SplitThreeNumeric
import Lemmas.DeletedWalshRank

namespace Spin10InstantonComplex

theorem hilbert_of_quartic_pair
    (h : (Module.finrank ℂ (splitTail 2), Module.finrank ℂ ((splitTail 2).map (delProj 4))) = (20803,19409)) :
    (∀ k : Fin 4, Module.finrank ℂ (CF (k.val+1) ⧸ splitIdeal (k.val+1)) = quotientTarget k) ∧
    (∀ (k : Fin 4) (a : Fin 32), Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k) := by
  obtain ⟨hf, hd⟩ := Prod.mk.inj h
  constructor
  · apply splitHilbert_numeric
    intro i
    fin_cases i
    · exact tailMatrix_rank_two
    · exact tailMatrix_rank_three
    · exact (splitTail_finrank_matrix 2).symm.trans hf
  · exact deletedHilbert_of_walsh_quartic ((delIdeal_finrank_walsh 2).symm.trans hd)

end Spin10InstantonComplex
