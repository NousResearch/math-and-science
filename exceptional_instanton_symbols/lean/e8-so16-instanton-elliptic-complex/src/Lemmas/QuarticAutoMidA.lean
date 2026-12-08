import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex
def midA : List (ℕ × ℕ) := [(6890632,70),(7152784,71),(6885961,83)]
set_option maxHeartbeats 35000000
set_option maxRecDepth 40000
private lemma checks : midA.all (fun p => quarticAuto true (deletedDecode8 p.1) p.2 == some p.2) = true := by decide +kernel
theorem quartic_deleted_midA (p) (h : p ∈ midA) : qRank true (deletedDecode8 p.1) = p.2 := quartic_auto_rank _ _ _ (beq_iff_eq.mp (List.all_eq_true.mp checks p h))
end E8So16InstantonComplex
