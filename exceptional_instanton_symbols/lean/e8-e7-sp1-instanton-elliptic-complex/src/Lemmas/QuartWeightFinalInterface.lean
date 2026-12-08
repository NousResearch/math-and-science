import Lemmas.QuartWeightCanonicalD
import Lemmas.QuartWeightGroupFull
import Lemmas.QuartWeightRawFull
import Lemmas.QuartWeightRawDel
import Lemmas.QuartWeightTableFunctional
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
attribute [local irreducible] cF cD rawF tableD freqsF canonFast canonKey records representatives
lemma ct_invariant (d : Bool) (l : List (Nat × Nat)) : weighted l (blockRank d) = weighted (l.map (ct d)) (blockRank d) := by
  simp only [weighted,List.map_map,Function.comp_def,ct,fast_eq,canon_rank]
theorem canonical_dimension (d : Bool) : idealDim false 4 d = weighted (canonWeights d) (blockRank d) := by
  rw [raw_dimension]; cases d
  · change weighted (rawTable false) _ = weighted freqsF _
    rw [raw_table_full,ct_invariant false rawF,show rawF.map (ct false) = cF from fullCert,group_full]
  · change weighted (rawTable true) _ = weighted cD _
    rw [raw_table_deleted,ct_invariant true tableD,show tableD.map (ct true) = cD from delCert]
theorem dimension_of_representatives (d : Bool) (h : ∀ w n, (w,n) ∈ representatives d → blockRank d w = n) : idealDim false 4 d = target d := (canonical_dimension d).trans (equals_fun d _ h)
theorem full_of_representatives (h : ∀ w n, (w,n) ∈ representatives false → blockRank false w = n) : idealDim false 4 false = 823788 := dimension_of_representatives false h
theorem deleted_of_representatives (h : ∀ w n, (w,n) ∈ representatives true → blockRank true w = n) : idealDim false 4 true = 808804 := dimension_of_representatives true h
end E8E7Sp1InstantonComplex.QuartWeights
