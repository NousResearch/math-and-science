import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex
def midB : List (ℕ × ℕ) := [(7152201,89),(7185481,90),(7189641,90),(7190161,90)]
set_option maxHeartbeats 45000000
set_option maxRecDepth 40000
private lemma checks : midB.all (fun p => quarticAuto true (deletedDecode8 p.1) p.2 == some p.2) = true := by decide +kernel
theorem quartic_deleted_midB (p) (h : p ∈ midB) : qRank true (deletedDecode8 p.1) = p.2 := quartic_auto_rank _ _ _ (beq_iff_eq.mp (List.all_eq_true.mp checks p h))
end E8So16InstantonComplex
