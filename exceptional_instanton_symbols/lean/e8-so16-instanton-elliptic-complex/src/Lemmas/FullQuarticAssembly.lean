import Lemmas.DeletedAssemblyCanonical
import Lemmas.QuarticSparseRanks
import Lemmas.QuarticSmallReps
namespace E8So16InstantonComplex
open private ds mem_ds from Lemmas.DeletedAssemblyReps
open private freq rank_freq flipFor from Lemmas.DeletedAssemblyCanonical
private def fullCode (r : ℕ) : ℕ := match r with
 | 2100 => 4793490 | 217 => 599186 | 765 => 2434194 | 16 => 74898 | 71 => 304274 | 269 => 2397330 | 4 => 38034 | 22 => 299666 | 90 => 2396754 | 1 => 37458 | 6 => 299594 | 27 => 2396745 | 28 => 2396747 | _ => 0
private def ranks : List ℕ := [2100,217,765,16,71,269,4,22,90,1,6,27,28]
private def test (w : Weight 4) := let r := quarticPredict w; decide (r = 0 ∨ (r ∈ ranks ∧ ∀ x, freq (xorWeight (flipFor w) w) x = freq (deletedDecode8 (fullCode r)) x))
set_option maxHeartbeats 4000000 in
private theorem checked : (ds 0 8).all test = true := by decide +kernel
private lemma canon (w : Weight 4) (hw : Monotone w) (hz : quarticPredict w ≠ 0) : quarticPredict w ∈ ranks ∧ qRank false w = qRank false (deletedDecode8 (fullCode (quarticPredict w))) := by
  obtain h|⟨hs,h⟩ : quarticPredict w = 0 ∨ (quarticPredict w ∈ ranks ∧ ∀ x, freq (xorWeight (flipFor w) w) x = freq (deletedDecode8 (fullCode (quarticPredict w))) x) := of_decide_eq_true (List.all_eq_true.mp checked w (mem_ds 0 8 w hw (fun i => Fin.zero_le _)))
  · contradiction
  exact ⟨hs,(quartic_xor_rank _ _).symm.trans (rank_freq _ _ h)⟩
private lemma cases_rank (h765 : qRank false (![2,2,2,2,2,2,1,1] : Weight 4) = 765) (h2100 : qRank false (fun _ => 2) = 2100) (r) (h : r ∈ ranks) : qRank false (deletedDecode8 (fullCode r)) = r := by
  simp only [ranks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals first
    | exact (congrArg (qRank false) (by decide +kernel : _ = (fun _ => 2 : Weight 4))).trans h2100
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,2,2,2,0] : Weight 4))).trans QuarticSparse.full217
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,2,2,1,1] : Weight 4))).trans h765
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,2,2,0,0] : Weight 4))).trans (QuarticSparse.rank16 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,2,1,1,0] : Weight 4))).trans (QuarticSparse.rank71 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,1,1,1,1] : Weight 4))).trans QuarticSparse.full269
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,1,1,0,0] : Weight 4))).trans quartic_rank_four_rep
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,1,1,1,1,0] : Weight 4))).trans (QuarticSparse.rank22 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,1,1,1,1,1,1] : Weight 4))).trans (QuarticSparse.rank90 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = smallDiagWeight 0)).trans (quartic_small_diagonal_ranks 0 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = smallDiagWeight 1)).trans (quartic_small_diagonal_ranks 1 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = (fun _ => 1 : Weight 4))).trans (QuarticSparse.rank27 false)
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![3,1,1,1,1,1,1,1] : Weight 4))).trans (QuarticSparse.rank28 false)
theorem full_total_of_two (h765 : qRank false (![2,2,2,2,2,2,1,1] : Weight 4) = 765) (h2100 : qRank false (fun _ => 2) = 2100) : blockTotal 4 false = 951956 := by
  rw [blockTotal_quartic]; refine (Finset.sum_congr rfl fun w _ => ?_).trans quarticPredict_total
  by_cases hz : quarticPredict w = 0
  · exact (quartic_rank_outside _ _ hz).trans hz.symm
  let p := Tuple.sort w
  have he := predict_perm w p
  obtain ⟨hc,hr⟩ := canon (w ∘ p) (Tuple.monotone_sort w) (by rwa [he])
  exact (quartic_perm_rank p false w).symm.trans (hr.trans ((cases_rank h765 h2100 _ hc).trans he))
end E8So16InstantonComplex
