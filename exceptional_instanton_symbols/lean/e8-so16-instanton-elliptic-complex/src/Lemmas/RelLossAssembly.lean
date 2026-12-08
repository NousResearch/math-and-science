import Lemmas.RelLossTwoZero
import Lemmas.FullQuarticAssembly
import Lemmas.QuarticJointAssembly
import Lemmas.RealQuarticLoss
import Lemmas.DelMedium262
namespace E8So16InstantonComplex
open private ds mem_ds W3d three cok from Lemmas.DeletedAssemblyReps
open private code coversD known knownR knownW from Lemmas.DeletedAssemblyPending
open private covered grouped midCovered from Lemmas.QuarticJointAssembly
open private fullCode ranks canon from Lemmas.FullQuarticAssembly
private def large (r : ℕ) := r = 765 ∨ r = 2100
private instance (r : ℕ) : Decidable (large r) := by unfold large; infer_instance
private lemma rankOther (r : ℕ) (hl : r ∈ ranks) (hn : ¬large r) : qRank false (deletedDecode8 (fullCode r)) = r := by
  simp only [ranks,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals first
    | exact (hn (by decide)).elim
    | exact (congrArg (qRank false) (by decide +kernel : _ = (![2,2,2,2,2,2,2,0] : Weight 4))).trans QuarticSparse.full217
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
private lemma fullOther (w : Weight 4) (hm : Monotone w) (hz : quarticPredict w ≠ 0) (hn : ¬large (quarticPredict w)) : qRank false w = quarticPredict w := by
  obtain ⟨hl,he⟩ := canon w hm hz; exact he.trans (rankOther _ hl hn)
private def exempt : List ℕ := [4793481,6890641,4793490,7152786,7152777,7185553,7189650]
private def relFive : List (ℕ × ℕ) := [(4793481,35),(6890641,7),(4793490,35),(7152786,1),(7152777,1)]
set_option maxHeartbeats 4500000 in
private theorem locCheck : (ds 0 8).all (fun w => decide (large (quarticPredict w) → code w ∈ exempt)) = true := by decide +kernel
private lemma delOther (w : Weight 4) (hm : Monotone w) (hp : quarticPredict w ≠ 0) (hn : code w ∉ exempt) : qRank true w = deletedPredict w := by
  have hw := mem_ds 0 8 w hm (fun _ => Fin.zero_le _)
  have hnL : ¬large (quarticPredict w) := fun h => hn ((of_decide_eq_true (List.all_eq_true.mp locCheck w hw)) h)
  have chk : (delVacuous w → deletedPredict w = quarticPredict w) ∧ (delMass w < 10 → deletedPredict w = 0) := of_decide_eq_true (List.all_eq_true.mp cok w hw)
  by_cases hv : delVacuous w
  · rw [deletedRank_vacuous w hv,chk.1 hv,fullOther w hm hp hnL]
  by_cases h0 : delMass w < 10
  · exact (deletedRank_lowMass w h0).trans (chk.2 h0).symm
  by_cases h3 : w = W3d
  · exact h3 ▸ three
  have hd : w ∈ deletedHardReps := List.mem_filter.mpr ⟨hw,decide_eq_true ⟨hp,hv,Nat.le_of_not_gt h0,h3⟩⟩
  obtain ⟨hP,hE⟩|⟨i,he,hr⟩ : ((code w,deletedPredict w) ∈ deletedRankPending ∧ deletedDecode8 (code w) = w) ∨ ∃ i, w = knownW i ∘ Fin.revPerm ∧ deletedPredict w = knownR true i := of_decide_eq_true (List.all_eq_true.mp coversD w hd)
  · let p := (code w,deletedPredict w)
    suffices h : qRank true (deletedDecode8 p.1) = p.2 by simpa only [p,hE] using h
    obtain hs|ha|hb|hk|hr := of_decide_eq_true (List.all_eq_true.mp grouped p hP)
    · exact quartic_deleted_small _ hP hs
    · exact quartic_deleted_midA _ ha
    · exact quartic_deleted_midB _ hb
    · exact midCovered _ hk
    · have hcov : ∀ a ∈ deletedFinalEight, a.1 ∈ exempt ∨ a = (6890569,262) := by decide +kernel
      obtain hh|hh := hcov p hr
      · exact (hn hh).elim
      · rw [hh]; exact del_medium262
  · rw [hr,he]; exact (quartic_perm_rank _ _ _).trans (known true i)
private def checkKey (w : Weight 4) := decide (code w ∈ exempt → deletedDecode8 (code w) = w ∧ (code w ∈ ([7185553,7189650] : List ℕ) ∨ (code w,quarticPredict w - deletedPredict w) ∈ relFive))
set_option maxHeartbeats 4500000 in
private theorem keyOK : (ds 0 8).all checkKey = true := by decide +kernel
private lemma sorted_loss (hs : ∀ p ∈ relFive, qRank false (deletedDecode8 p.1) ≤ qRank true (deletedDecode8 p.1) + p.2) (w : Weight 4) (hm : Monotone w) : qRank false w + deletedPredict w ≤ qRank true w + quarticPredict w := by
  have hl : deletedPredict w ≤ quarticPredict w := Nat.sub_le _ _
  by_cases hz : quarticPredict w = 0
  · simp [hz,quartic_rank_outside _ w hz,show deletedPredict w = 0 by omega]
  have hw := mem_ds 0 8 w hm (fun _ => Fin.zero_le _)
  by_cases he : code w ∈ exempt
  · obtain ⟨hd,h|h⟩ := of_decide_eq_true (List.all_eq_true.mp keyOK w hw) he
    · have e := rel_loss_two_zero _ h; rw [hd] at e; omega
    · have e := hs _ h; dsimp only at e; rw [hd] at e; omega
  · have hnL : ¬large (quarticPredict w) := fun h => he ((of_decide_eq_true (List.all_eq_true.mp locCheck w hw)) h)
    rw [fullOther w hm hz hnL,delOther w hm hz he,add_comm]
private lemma numer (a b : ℕ) (h : a + 936844 ≤ b + 951956) : a ≤ b + 15112 := by omega
theorem real_bounds_of_five_relative (hs : ∀ p ∈ ([(4793481,35),(6890641,7),(4793490,35),(7152786,1),(7152777,1)] : List (ℕ × ℕ)), qRank false (deletedDecode8 p.1) ≤ qRank true (deletedDecode8 p.1) + p.2) : RealDims ∧ RealBounds := by
  apply real_bounds_of_quartic_loss
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (w : Weight 4) _ => sorted_loss hs (w ∘ Tuple.sort w) (Tuple.monotone_sort w))
  simp only [quartic_perm_rank,predict_perm,deletedPredict_perm,Finset.sum_add_distrib,deletedPredict_total,quarticPredict_total] at h
  have hf : blockTotal 4 false = ∑ w : Weight 4, qRank false w := blockTotal_quartic false
  have hd : blockTotal 4 true = ∑ w : Weight 4, qRank true w := blockTotal_quartic true
  rw [hf,hd]; exact numer _ _ h
end E8So16InstantonComplex
