import Lemmas.HighestDeletionBalance
namespace E6InstantonComplex.HB
noncomputable section
abbrev Head (j : Fin 7) := {u : Row j false // u.1.1 0 = 0}
private def deleted (j : Fin 7) : {u : Row j false // ¬ u.1.1 0 = 0} ≃ Row j true where
 toFun u := ⟨u.1.1,u.1.2.1,fun _ => u.2⟩
 invFun u := ⟨⟨u.1,u.2.1,by simp⟩,u.2.2 rfl⟩
 left_inv _ := rfl
 right_inv _ := rfl
lemma row_count (j:Fin 7) : Nat.card (Row j false) = Nat.card (Head j) + Nat.card (Row j true) := by
 classical
 have h := Nat.card_congr (Equiv.sumCompl (fun u : Row j false => u.1.1 0=0)); rw [Nat.card_sum,Nat.card_congr (deleted j)] at h; exact h.symm
abbrev Pair53 := {p : Fin 53 × Fin 53 // p.1 < p.2}
private def trio (p:Pair53) : Tr := ⟨![0,p.1.1.succ,p.1.2.succ],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact Fin.succ_pos _; exact Fin.succ_lt_succ_iff.mpr p.2)⟩
private lemma grade_bound (u : Tr) (h : u.1 0=0) : 0 ≤ wt u+1 ∧ wt u+1 < 7 := by
 have hp := highestWeight_pair (drop u 0); rw [weight_drop u 0,h,(highestWeight_top 0).2 rfl]; omega
private def index (u : Tr) (h : u.1 0=0) : Fin 7 := ⟨(wt u+1).toNat,by have := grade_bound u h; omega⟩
private lemma idx (u : Tr) (h : u.1 0=0) : wt u = ((index u h).val:ℤ)-1 := by have := grade_bound u h; unfold index; simp only; omega
private def pack (p : Pair53) : Σ j, Head j := ⟨index (trio p) rfl,⟨⟨trio p,idx _ _,by simp⟩,rfl⟩⟩
private def unp (s : Σ j, Head j) : Pair53 := by
 let u := s.2.1.1
 have h1 : u.1 1 ≠ 0 := by have h := u.2 (by decide : (0:Fin 3)<1); omega
 have h2 : u.1 2 ≠ 0 := by have h := u.2 (by decide : (0:Fin 3)<2); omega
 exact ⟨((u.1 1).pred h1,(u.1 2).pred h2),(Fin.pred_lt_pred_iff (ha:=h1) (hb:=h2)).mpr (u.2 (by decide : (1:Fin 3)<2))⟩
private lemma head_ext {s t : Σ j, Head j} (h : s.2.1.1=t.2.1.1) : s=t := by
 rcases s with ⟨j,⟨⟨u,hw,hh⟩,hz⟩⟩; rcases t with ⟨k,⟨⟨v,hv,hh'⟩,hz'⟩⟩; change u=v at h; subst v; have he : j=k := Fin.ext (by omega); subst k; rfl
private def pairEquiv : (Σ j, Head j) ≃ Pair53 where
 toFun := unp
 invFun := pack
 right_inv p := by apply Subtype.ext; apply Prod.ext; exact Fin.pred_succ (h:=Fin.succ_ne_zero _) p.1.1; exact Fin.pred_succ (h:=Fin.succ_ne_zero _) p.1.2
 left_inv s := by
   apply head_ext; rcases s with ⟨j,⟨⟨u,hw,hh⟩,hz⟩⟩
   apply Subtype.ext; funext i; fin_cases i
   · exact hz.symm
   · exact Fin.succ_pred (u.1 1) (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<1))))
   · exact Fin.succ_pred (u.1 2) (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<2))))
set_option maxHeartbeats 5000000 in
lemma count_heads : ∑ j : Fin 7, Nat.card (Head j) = 1378 := by
 rw [← Nat.card_sigma,Nat.card_congr pairEquiv,Nat.card_eq_fintype_card]; decide +kernel
theorem of_loss (h : ∑ j : Fin 7, rk (ideal j false) = 79 + ∑ j : Fin 7, rk (ideal j true)) : ∑ j : Fin 7, rk (highestBlock j).range = 1299 := by
 have eqs (j : Fin 7) : rk (highestBlock j).range + rk (ideal j false) = Nat.card (Head j) + rk (ideal j true) := by have q := deletion_balance j; rw [row_count] at q; omega
 have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => eqs j); simp only [Finset.sum_add_distrib,count_heads] at eq; omega
end
end E6InstantonComplex.HB
