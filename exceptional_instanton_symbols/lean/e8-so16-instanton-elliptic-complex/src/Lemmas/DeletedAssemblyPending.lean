import Lemmas.DeletedAssemblyCanonical
import Lemmas.QuarticSmallRepsDiagonal
import Lemmas.QuarticSmallRepsSixteen
namespace E8So16InstantonComplex
private def knownW : Fin 5 → Weight 4 := Fin.cases (![2,2,2,2,2,2,0,0] : Weight 4) smallDiagWeight
private def knownR (d : Bool) : Fin 5 → ℕ := Fin.cases (if d then 15 else 16) (if d then ![0,0,15,21] else ![1,6,22,28])
private lemma known (d : Bool) (i : Fin 5) : qRank d (knownW i) = knownR d i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact quartic_small_sixteen d
  · cases d <;> exact quartic_small_diagonal_ranks j _
def deletedFullPending : List (ℕ × ℕ) := [(599186,217),(304274,71),(2396754,90),(2396745,27)]
def deletedRankPending : List (ℕ × ℕ) := [(6885952,1),(7152192,1),(6890560,4),(7185472,1),(7152768,4),(6853192,5),(7148104,6),(6890056,21),(7184968,6),(4793416,64),(7152712,22),(7189576,6),(6890632,70),(7185544,22),(4793488,210),(7152784,71),(7189648,22),(4756041,56),(7115337,26),(6885961,83),(7180873,28),(4792905,234),(7152201,89),(7189065,27),(6890569,262),(7185481,90),(7190089,28),(4793481,730),(7152777,268),(7189641,90),(6890641,758),(7185553,269),(7190161,90),(4793490,2065),(7152786,764),(7189650,269)]
private def code (w : Weight 4) := ∑ i, (w i).val * 8^i.val
private def ff (p : ℕ × ℕ) := decide (p ∈ deletedFullPending ∨ ∃ i, deletedDecode8 p.1 = knownW i ∧ p.2 = knownR false i)
private def hh (w : Weight 4) := decide (((code w,deletedPredict w) ∈ deletedRankPending ∧ deletedDecode8 (code w) = w) ∨ ∃ i, w = knownW i ∘ Fin.revPerm ∧ deletedPredict w = knownR true i)
private theorem coversF : deletedCanonicalFull.all ff = true := by decide +kernel
set_option maxHeartbeats 2400000 in
private theorem coversD : deletedHardReps.all hh = true := by decide +kernel
lemma deleted_pending_sizes : deletedFullPending.length = 4 ∧ deletedRankPending.length = 36 := by decide +kernel
theorem deleted_total_of_pending (full : ∀ p ∈ deletedFullPending, qRank false (deletedDecode8 p.1) = p.2) (hard : ∀ p ∈ deletedRankPending, qRank true (deletedDecode8 p.1) = p.2) : blockTotal 4 true = 936844 := by
  apply deleted_total_of_canonical
  · intro p hp
    obtain h|⟨i,he,hr⟩ : p ∈ deletedFullPending ∨ ∃ i, deletedDecode8 p.1 = knownW i ∧ p.2 = knownR false i := of_decide_eq_true (List.all_eq_true.mp coversF p hp)
    · exact full p h
    · rw [he,hr]; exact known false i
  · intro w hw
    obtain ⟨hp,he⟩|⟨i,he,hr⟩ : ((code w,deletedPredict w) ∈ deletedRankPending ∧ deletedDecode8 (code w) = w) ∨ ∃ i, w = knownW i ∘ Fin.revPerm ∧ deletedPredict w = knownR true i := of_decide_eq_true (List.all_eq_true.mp coversD w hw)
    · exact (congrArg (qRank true) he.symm).trans (hard (code w,deletedPredict w) hp)
    · rw [hr,he]; exact (quartic_perm_rank _ _ _).trans (known true i)
end E8So16InstantonComplex
