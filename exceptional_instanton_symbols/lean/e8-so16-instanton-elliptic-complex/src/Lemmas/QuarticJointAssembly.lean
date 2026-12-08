import Lemmas.QuarticAutoSmall
import Lemmas.QuarticAutoMidA
import Lemmas.QuarticAutoMidB
import Lemmas.QuarticSparseRanks
namespace E8So16InstantonComplex
private lemma shared : ∀ p ∈ deletedFullPending, qRank false (deletedDecode8 p.1) = p.2 := by
  intro p h; simp only [deletedFullPending,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (congrArg (qRank false) (by decide +kernel : deletedDecode8 599186 = (![2,2,2,2,2,2,2,0] : Weight 4))).trans QuarticSparse.full217
  · exact (congrArg (qRank false) (by decide +kernel : deletedDecode8 304274 = (![2,2,2,2,2,1,1,0] : Weight 4))).trans (QuarticSparse.rank71 false)
  · exact (congrArg (qRank false) (by decide +kernel : deletedDecode8 2396754 = (![2,2,1,1,1,1,1,1] : Weight 4))).trans (QuarticSparse.rank90 false)
  · exact (congrArg (qRank false) (by decide +kernel : deletedDecode8 2396745 = (fun _ => 1 : Weight 4))).trans (QuarticSparse.rank27 false)
private def covered : List (ℕ × ℕ) := [(4793416,64),(4793488,210),(4756041,56),(4792905,234)]
private lemma midCovered : ∀ p ∈ covered, qRank true (deletedDecode8 p.1) = p.2 := by
  intro p h; simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (congrArg (qRank true) (by decide +kernel : deletedDecode8 4793416 = (![2,2,2,2,2,1,1,0] : Weight 4) ∘ Fin.revPerm)).trans ((quartic_perm_rank _ _ _).trans (QuarticSparse.rank71 true))
  · exact (congrArg (qRank true) (by decide +kernel : deletedDecode8 4793488 = (![2,2,2,2,2,2,2,0] : Weight 4) ∘ Fin.revPerm)).trans ((quartic_perm_rank _ _ _).trans QuarticSparse.deleted210)
  · exact (congrArg (qRank true) (by decide +kernel : deletedDecode8 4756041 = (![2,2,1,1,1,1,1,1] : Weight 4) ∘ Fin.revPerm)).trans ((quartic_perm_rank _ _ _).trans (QuarticSparse.rank90 true))
  · exact (congrArg (qRank true) (by decide +kernel : deletedDecode8 4792905 = (![2,2,2,2,1,1,1,1] : Weight 4) ∘ Fin.revPerm)).trans ((quartic_perm_rank _ _ _).trans QuarticSparse.deleted234)
def deletedFinalEight : List (ℕ × ℕ) := [(6890569,262),(4793481,730),(7152777,268),(6890641,758),(7185553,269),(4793490,2065),(7152786,764),(7189650,269)]
private lemma grouped : deletedRankPending.all (fun p => decide (p.2 ≤ 30 ∨ p ∈ midA ∨ p ∈ midB ∨ p ∈ covered ∨ p ∈ deletedFinalEight)) = true := by decide +kernel
theorem deleted_total_of_eight (h : ∀ p ∈ deletedFinalEight, qRank true (deletedDecode8 p.1) = p.2) : blockTotal 4 true = 936844 := by
  apply deleted_total_of_pending shared; intro p hp
  obtain hs|ha|hb|hk|hr := of_decide_eq_true (List.all_eq_true.mp grouped p hp)
  · exact quartic_deleted_small _ hp hs
  · exact quartic_deleted_midA _ ha
  · exact quartic_deleted_midB _ hb
  · exact midCovered _ hk
  · exact h _ hr
end E8So16InstantonComplex
