import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex
private def small := deletedRankPending.filter (fun p => decide (p.2 ≤ 30))
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
private lemma checks : small.all (fun p => quarticAuto true (deletedDecode8 p.1) p.2 == some p.2) = true := by decide +kernel
theorem quartic_deleted_small (p) (hp : p ∈ deletedRankPending) (h : p.2 ≤ 30) : qRank true (deletedDecode8 p.1) = p.2 := quartic_auto_rank _ _ _ (beq_iff_eq.mp (List.all_eq_true.mp checks p (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩)))
end E8So16InstantonComplex
