import Lemmas.QuarticDeletedThree
import Lemmas.DeletedAssembly
namespace E8So16InstantonComplex
private def ds (lo : Fin 5) : (n : ℕ) → List (Fin n → Fin 5)
 | 0 => [Fin.elim0]
 | n+1 => (List.finRange 5).flatMap fun a => if lo ≤ a then (ds a n).map (Fin.cons a) else []
private lemma mem_ds (lo : Fin 5) (n : ℕ) (w : Fin n → Fin 5) (h : Monotone w) (hb : ∀ i, lo ≤ w i) : w ∈ ds lo n := by
  induction n generalizing lo with
  | zero => simp [ds,Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    rw [ds,List.mem_flatMap]; refine ⟨w 0,by simp,?_⟩
    rw [ite_eq_left (hb 0),List.mem_map]; refine ⟨fun i => w i.succ,ih _ _ (fun i j hij => h (Nat.succ_le_succ hij)) (fun i => h (Fin.zero_le _)),?_⟩; exact Fin.cons_self_tail w
private def W3d : Weight 4 := ![0,0,1,1,2,2,2,2]
private theorem three : qRank true W3d = deletedPredict W3d := by
  have hw : W3d = (![2,2,2,2,1,1,0,0] : Weight 4) ∘ Fin.revPerm := by funext i; fin_cases i <;> rfl
  have hv : deletedPredict W3d = 3 := by decide +kernel
  rw [hv,hw]; exact (quartic_perm_rank _ _ _).trans quartic_deleted_three_rep
def deletedFullReps : List (Weight 4) := (ds 0 8).filter (fun w => decide (quarticPredict w ≠ 0 ∧ delVacuous w))
def deletedHardReps : List (Weight 4) := (ds 0 8).filter (fun w => decide (quarticPredict w ≠ 0 ∧ ¬ delVacuous w ∧ 10 ≤ delMass w ∧ w ≠ W3d))
private def ck (w : Weight 4) := decide ((delVacuous w → deletedPredict w = quarticPredict w) ∧ (delMass w < 10 → deletedPredict w = 0))
set_option maxHeartbeats 2400000 in
private theorem cok : (ds 0 8).all ck = true := by decide +kernel
set_option maxHeartbeats 2400000 in
lemma deleted_rep_sizes : deletedFullReps.length = 41 ∧ deletedHardReps.length = 39 := by decide +kernel
theorem deleted_total_of_rep_certificates
    (full : ∀ w ∈ deletedFullReps, qRank false w = quarticPredict w)
    (hard : ∀ w ∈ deletedHardReps, qRank true w = deletedPredict w) : blockTotal 4 true = 936844 := by
  apply deleted_total_of_sorted; intro w hm hp
  have mem := mem_ds 0 8 w hm (fun _ => Fin.zero_le _)
  have chk : (delVacuous w → deletedPredict w = quarticPredict w) ∧ (delMass w < 10 → deletedPredict w = 0) := of_decide_eq_true (List.all_eq_true.mp cok w mem)
  by_cases hv : delVacuous w
  · exact (deletedRank_vacuous w hv).trans ((full w (List.mem_filter.mpr ⟨mem,decide_eq_true ⟨hp,hv⟩⟩)).trans (chk.1 hv).symm)
  by_cases h0 : delMass w < 10
  · exact (deletedRank_lowMass w h0).trans (chk.2 h0).symm
  by_cases h3 : w = W3d
  · exact h3 ▸ three
  exact hard w (List.mem_filter.mpr ⟨mem,decide_eq_true ⟨hp,hv,Nat.le_of_not_gt h0,h3⟩⟩)
end E8So16InstantonComplex
