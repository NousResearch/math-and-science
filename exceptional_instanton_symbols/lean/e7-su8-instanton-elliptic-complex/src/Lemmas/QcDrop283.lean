import Lemmas.QcDrop113
import Lemmas.QcDropJ
import Lemmas.QcDropK
import Lemmas.QcDropL
import Lemmas.QcDropM
namespace E7Su8InstantonComplex.QcPacked.Drop
def table283 : List (ℕ × ℕ) := [(12222223,282),(12232222,278),(22221223,278),(22231222,261)]
theorem ranks283 (a n : ℕ) (h : (a,n) ∈ table283) : qcRepRank true (qcDec a) = n := by
  simp only [table283,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  exacts [rankJ,rankK,rankL,rankM]
def table13 := table113 ++ table283
theorem ranks13 (a n : ℕ) (h : (a,n) ∈ table13) : qcRepRank true (qcDec a) = n := by
  rcases List.mem_append.mp h with h|h
  · exact ranks113 _ _ h
  · exact ranks283 _ _ h
example : table13.length = 13 ∧ (table13.map Prod.fst).Nodup := by decide +kernel
end E7Su8InstantonComplex.QcPacked.Drop
