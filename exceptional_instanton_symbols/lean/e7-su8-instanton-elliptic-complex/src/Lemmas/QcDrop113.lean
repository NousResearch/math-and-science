import Lemmas.QcDropBC
import Lemmas.QcDropDE
import Lemmas.QcDropFG
import Lemmas.QcDropHI
namespace E7Su8InstantonComplex.QcPacked.Drop
def table113 : List (ℕ × ℕ) := [(11222233,113),(11232223,113),(11332222,113),(12221233,113),(12231223,112),(12331222,108),(22221133,113),(22231123,108),(22331122,91)]
theorem ranks113 (a n : ℕ) (h : (a,n) ∈ table113) : qcRepRank true (qcDec a) = n := by
  simp only [table113,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  exacts [rankA,ranksBC.1,ranksBC.2,ranksDE.1,ranksDE.2,ranksFG.1,ranksFG.2,ranksHI.1,ranksHI.2]
end E7Su8InstantonComplex.QcPacked.Drop
