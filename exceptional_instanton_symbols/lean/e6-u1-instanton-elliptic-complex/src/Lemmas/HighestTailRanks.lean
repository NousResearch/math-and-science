import Lemmas.HighestDeletedIdeal
namespace E6InstantonComplex.HB
noncomputable section
private def splitSide (i : IX) := i.val<27
private lemma half_bound : ∀ i:IX, highestWeight i ≤ 2 ∧ (i.val≥27 → highestWeight i ≤ 0) ∧ (i ≠ 0 → highestWeight i ≤ 1) := by decide
private lemma pure (k:TFLabel) (a b:IX) (h : splitSide a ↔ splitSide b) : coeff (chartZM k) a b = 0 := by
 induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> simp only [coeff,Fin.addCases_left,Fin.addCases_right] <;> simp only [splitSide,Fin.val_castAdd,Fin.val_natAdd] at h <;> omega
private lemma weight4 (u:Tr) (hw : 4 ≤ wt u ∨ (3 ≤ wt u ∧ u.1 0 ≠ 0)) : ∀ i:Fin 3, splitSide (u.1 i) := by
 have b0 := (half_bound (u.1 0)).1
 have h1 : u.1 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<1)))
 have h2 : u.1 2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (u.2 (by decide : (0:Fin 3)<2)))
 have b1 := (half_bound _).2.2 h1; have b2 := (half_bound _).2.2 h2
 unfold wt at hw; intro i; by_contra e; have he := (half_bound (u.1 i)).2.1 (show (u.1 i).val≥27 from Nat.le_of_not_gt e)
 rcases hw with hw|⟨hw,hz⟩
 · fin_cases i <;> lia
 · have bz := (half_bound _).2.2 hz; fin_cases i <;> lia
theorem tail_zero (j:Fin 7) (d:Bool) (h : 5 ≤ j.val ∨ (4 ≤ j.val ∧ d=true)) : Zspace j d = ⊥ := by
 apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩; change (fun u : Row j d => (colZ b.1 b.2 u.val : ℂ)) = 0; funext u
 have hw := u.2.1; have hd := u.2.2; have pp := weight4 u.val (by rcases h with q|⟨q,rfl⟩; left; omega; right; exact ⟨by omega,hd rfl⟩)
 have hz (t:IncTuple 2) (h':∀ i,splitSide (t.1 i)) : pairZ b.2 t = 0 := by rw [pairZ,pure _ _ _ (iff_of_true (h' _) (h' _)),pure _ _ _ (iff_of_true (h' _) (h' _)),sub_self]
 have cz : colZ b.1 b.2 u.val = 0 := by unfold colZ; apply Finset.sum_eq_zero; intro i _; rw [hz _ (fun k => pp (i.succAbove k))]; simp
 simp [cz]
end
end E6InstantonComplex.HB
