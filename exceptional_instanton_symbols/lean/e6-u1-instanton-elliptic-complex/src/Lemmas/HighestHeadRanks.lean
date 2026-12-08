import Lemmas.HighestTailRanks
namespace E6InstantonComplex.HB
noncomputable section
abbrev PosPair (j:Fin 7) := {p : Fin 53 × Fin 53 // p.1<p.2 ∧ highestWeight p.1.succ + highestWeight p.2.succ = (j.val:ℤ)-3}
private def headPair (j : Fin 7) : Head j ≃ PosPair j where
 toFun s := by
   let u := s.1.1
   have h1 : u.1 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<1)))
   have h2 : u.1 2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<2)))
   refine ⟨((u.1 1).pred h1,(u.1 2).pred h2),(Fin.pred_lt_pred_iff (ha:=h1) (hb:=h2)).mpr (u.2 (by decide : (1:Fin 3)<2)),?_⟩
   change highestWeight ((u.1 1).pred h1).succ + highestWeight ((u.1 2).pred h2).succ = _
   rw [Fin.succ_pred,Fin.succ_pred]; have hw := s.1.2.1; change highestWeight (u.1 0) + _ = _ at hw; rw [s.2,(highestWeight_top 0).2 rfl] at hw; lia
 invFun p := by
   let u : Tr := ⟨![0,p.1.1.succ,p.1.2.succ],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact Fin.succ_pos _; exact Fin.succ_lt_succ_iff.mpr p.2.1)⟩
   refine ⟨⟨u,?_,by simp⟩,rfl⟩; change highestWeight 0 + (highestWeight p.1.1.succ + highestWeight p.1.2.succ) = _; rw [(highestWeight_top 0).2 rfl,p.2.2]; omega
 left_inv s := by
   apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i; fin_cases i
   · exact s.2.symm
   · exact Fin.succ_pred (s.1.1.1 1) (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (s.1.1.2 (by decide : (0:Fin 3)<1))))
   · exact Fin.succ_pred (s.1.1.1 2) (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (s.1.1.2 (by decide : (0:Fin 3)<2))))
 right_inv p := by apply Subtype.ext; apply Prod.ext; exact Fin.pred_succ (h:=Fin.succ_ne_zero _) p.1.1; exact Fin.pred_succ (h:=Fin.succ_ne_zero _) p.1.2
set_option maxHeartbeats 8000000 in
lemma heads (j:Fin 7) : Nat.card (Head j) = ![16,140,336,446,320,120,0] j := by
 rw [Nat.card_congr (headPair j),Nat.card_eq_fintype_card]; fin_cases j <;> decide +kernel
lemma block_bal (j:Fin 7) : rk (highestBlock j).range + rk (Zspace j false) = ![16,140,336,446,320,120,0] j + rk (Zspace j true) := by
 have h := deletion_balance j; rw [row_count,heads,ideal_Z,ideal_Z] at h; omega
theorem tail_ranks : rk (highestBlock 5).range = 120 ∧ rk (highestBlock 6).range = 0 := by
 have h5 := block_bal 5; have h6 := block_bal 6
 rw [tail_zero 5 false (Or.inl (by decide)),tail_zero 5 true (Or.inl (by decide))] at h5
 rw [tail_zero 6 false (Or.inl (by decide)),tail_zero 6 true (Or.inl (by decide))] at h6
 simp only [rk,finrank_bot,add_zero] at h5 h6
 exact ⟨h5,h6⟩
end
end E6InstantonComplex.HB
