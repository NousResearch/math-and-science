import Lemmas.QcKnown
namespace E7Su8InstantonComplex
def qcDec (n : ℕ) : List ℤ := List.ofFn (fun j : Fin 8 => ((n / 10^(7-j.val) % 10 : ℕ) : ℤ))
def qcInherited66 : List (ℕ × ℕ) := [(101122334,1),(101123333,4),(101132234,1),(101132333,4),(101142233,1),(101221334,1),(101222234,3),(101222333,12),(101231234,1),(101231333,4),(101232224,3),(101232233,12),(101241233,1),(101242223,3),(101331224,1),(101331233,4),(101332223,12),(101341223,1),(101342222,3),(102221234,3),(102221333,12),(102222224,10),(102222233,34),(102231134,1),(102231224,3),(102231233,12),(102232223,34),(102241133,1),(102241223,3),(102242222,10),(102331124,1),(102331133,4),(102331223,12),(102332222,34),(102341123,1),(102341222,3),(103331123,4),(103331222,12),(103341122,1),(111112334,4),(111121334,4),(111122234,12),(111131234,4),(111132224,12),(111220334,1),(111221234,12),(111222224,34),(111230234,1),(111231134,4),(111231224,12),(111330224,1),(111331124,4),(112220234,3),(112221134,12),(112221224,34),(112230134,1),(112230224,3),(112231124,12),(112330124,1),(112331114,4),(122220134,3),(122220224,10),(122221124,34),(122230124,3),(122231114,12),(122330114,1)]
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def qcSort (w : QcWeight) := (List.ofFn w).insertionSort (· ≤ ·)
lemma qcSort_eq (w : QcWeight) : qcKey false w = qcSort w := List.mergeSort_eq_insertionSort (· ≤ ·) _
private lemma checks : qcInherited66.all (fun p => let k := qcDec p.1; qcExtreme k && decide ((qcSort (qcRep k),p.2) ∈ qcKnown)) = true := by decide +kernel
lemma qc_inherited_count : (qcInherited66.map (fun p => qcDec p.1)).Nodup ∧ qcInherited66.length = 66 := by decide +kernel
theorem qc_inherited66_ranks (x n : ℕ) (h : (x,n) ∈ qcInherited66) : qcRepRank true (qcDec x) = n := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks (x,n) h); apply qc_inherit_known _ _ _ hh.1; rw [qcSort_eq]; exact of_decide_eq_true hh.2
end E7Su8InstantonComplex
