import Lemmas.RelQuarticCover
import Lemmas.FourSyzygyMerge
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse ZRows
private lemma supp_addTerm (k : ℕ) (z : ℤ) (l : ZL) (p : ℕ×ℤ) (hp : p ∈ addTerm k z l) : p.1=k ∨ ∃ q ∈ l, q.1 = p.1 := by
  induction l with
  | nil => simp [addTerm] at hp; simp [hp]
  | cons q l ih => obtain ⟨j,u⟩ := q; unfold addTerm at hp; split at hp
                   · rcases List.mem_cons.mp hp with rfl|hp; exact Or.inl rfl; exact Or.inr ⟨p,hp,rfl⟩
                   · split at hp <;> rcases List.mem_cons.mp hp with rfl|hp
                     · exact Or.inl (by simp_all)
                     · exact Or.inr ⟨p,by simp [hp],rfl⟩
                     · exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
                     · rcases ih hp with hh|⟨q,hq,hh⟩; exact Or.inl hh; exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hh⟩
private lemma sorted_add (k : ℕ) (z : ℤ) (l : ZL) (h : l.Pairwise (fun a b => a.1 < b.1)) : (addTerm k z l).Pairwise (fun a b => a.1 < b.1) := by
  induction l with
  | nil => simp [addTerm]
  | cons q l ih => obtain ⟨j,u⟩ := q; obtain ⟨hs,ht⟩ := List.pairwise_cons.mp h; unfold addTerm; split <;> rename_i hh
                   · apply List.pairwise_cons.mpr ⟨?_,h⟩; intro p hp; rcases List.mem_cons.mp hp with rfl|hp; exact hh; exact hh.trans (hs p hp)
                   · split <;> rename_i hkj
                     · subst j; exact List.pairwise_cons.mpr ⟨hs,ht⟩
                     · apply List.pairwise_cons.mpr ⟨?_,ih ht⟩; intro p hp; rcases supp_addTerm _ _ _ _ hp with hh'|⟨q,hq,he⟩;
                       · dsimp only; rw [hh']; omega
                       · rw [←he]; exact hs q hq
private lemma sorted_norm (l : ZL) : (C3Sparse.normalize l).Pairwise (fun a b => a.1 < b.1) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons q l ih => exact sorted_add _ _ _ ih
private lemma absent (r:ZL) (k:ℕ) (h:∀ p ∈ r,p.1≠k) : val r k=0 := by
  induction r with
  | nil => rfl
  | cons q r ih => rw [valCons,ite_eq_right (h q (by simp)),zero_add]; exact ih (fun p hp => h p (by simp [hp]))
private lemma allZero (l:ZL) (h : l.Pairwise (fun a b => a.1 < b.1)) (hz : ∀ a,val l a=0) : l.all (fun p => p.2 == 0) := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨hs,ht⟩ := List.pairwise_cons.mp h; have hp := hz p.1; rw [valCons,ite_eq_left rfl,absent _ _ (fun q hq => (hs q hq).ne'),add_zero] at hp; simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq]; refine ⟨hp,ih ht (fun a => ?_)⟩; have ee := hz a; rw [valCons,hp,ite_self,zero_add] at ee; exact ee
private lemma zero_complete (l:ZL) (h:∀ a,val l a=0) : (C3Sparse.normalize l).all (fun p => p.2 == 0) := allZero _ (sorted_norm l) (fun a => (eval_normalize l a).trans (h a))
noncomputable def plusR (n : ℕ) := (fRow n).foldr (fun q acc => FourSyz.zipR 420 (scale q.2 (bRow q.1)) acc) []
private lemma plus_spec (n a : ℕ) : val (plusR n) a = val (combine bRow (fRow n)) a := by
  unfold plusR; generalize fRow n = l; induction l with | nil => rfl | cons q l ih => change val (FourSyz.zipR _ _ _) a = val (scale q.2 (bRow q.1) ++ combine bRow l) a; rw [FourSyz.val_zip,valAppend,ih]
noncomputable def fastR (n : ℕ) := let x := C3Sparse.normalize (scale (fac n) (enrich (FourSyz.vw n))); decide (fac n≠0) && (fRow n).all (fun p => decide (p.1 < 8036)) && (FourSyz.zipR 420 x (scale (-1) (plusR n))).all (fun p => p.2 == 0)
theorem fast_sound (n : ℕ) (h : fastR n) : rowTest n := by
  obtain ⟨⟨hd,hb⟩,hz⟩ := (show (_ ∧ _) ∧ _ from by simpa only [fastR,Bool.and_eq_true] using h)
  apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd,?_⟩,hb⟩; apply zero_complete; intro a
  rw [valAppend,val_scale' (-1)]
  have he := valZero _ hz a; rw [FourSyz.val_zip,eval_normalize,val_scale' (-1),plus_spec] at he; exact he
end F4Sp3Sp1InstantonComplex.RelQ
