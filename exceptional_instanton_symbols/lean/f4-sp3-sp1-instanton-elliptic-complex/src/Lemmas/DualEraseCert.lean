import Lemmas.DualEraseData
namespace F4Sp3Sp1InstantonComplex
private theorem hsafe : ∀ i g, (safeD i g).all (fun p => decide (goodP i p.1)) = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma dual_checks : ∀ (g j : Fin 24) (b : Bool), ((if b then dualA g else dualB g).map (fun p => p.2 * splitEntry j p.1.1 p.1.2)).sum = if j = g then zdiag g else 0 := by
  simp only [fastSplitEntry_spec]; decide +kernel
theorem dual_erase_cert (i : Fin 28) (g j : Fin 24) : ((safeD i g).map (fun p => p.2 * (if goodP i p.1 then splitEntry j p.1.1 p.1.2 else 0))).sum = if j = g then zdiag g else 0 := by
  have h : ((safeD i g).map (fun p => p.2 * (if goodP i p.1 then splitEntry j p.1.1 p.1.2 else 0))) = ((safeD i g).map (fun p => p.2 * splitEntry j p.1.1 p.1.2)) := by
    apply List.map_congr_left; intro p hp
    have H := of_decide_eq_true (List.all_eq_true.mp (hsafe i g) p hp)
    simp [H]
  rw [h]; exact dual_checks g j _
end F4Sp3Sp1InstantonComplex
