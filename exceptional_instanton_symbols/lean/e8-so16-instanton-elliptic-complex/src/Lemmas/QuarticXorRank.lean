import Lemmas.MonomialBlocks
import Lemmas.QuarticFourRep
namespace E8So16InstantonComplex
noncomputable section
lemma reord_mass {k} (p : Equiv.Perm (Fin 128)) (t : IncTuple k) (i : Fin 8) : mass (reord p t) i = ∑ j : Fin k, qbit (p (t.val j)) i := Equiv.sum_comp (Tuple.sort (p ∘ t.val)) (fun j => qbit (p (t.val j)) i)
private lemma bit_spec (a i : ℕ) : (a >>> i) % 2 = if a.testBit i then 1 else 0 := by rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]; split_ifs <;> simp_all
private lemma xor_bit (m a : Fin 128) (i : Fin 8) : qbit (xorIdx m a) i = if (splitMask m).testBit i.val then 1 - qbit a i else qbit a i := by
  simp only [qbit,xorIdx_mask,bit_spec,Nat.testBit_xor]; cases (splitMask a).testBit i.val <;> cases (splitMask m).testBit i.val <;> decide
lemma xor_mass {k} (m : Fin 128) (t : IncTuple k) (i : Fin 8) : mass (reord (xorPerm m) t) i = if (splitMask m).testBit i.val then k - mass t i else mass t i := by
  rw [reord_mass]; change (∑ j, qbit (xorIdx m (t.val j)) i) = _
  simp_rw [xor_bit]; cases h : (splitMask m).testBit i.val
  · rfl
  · simp only [ite_true]; have hb (j : Fin k) : qbit (t.val j) i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (j : Fin k) _ => Nat.sub_add_cancel (hb j))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    change (∑ j : Fin k, (1 - qbit (t.val j) i)) = k - (∑ j, qbit (t.val j) i); omega

def xorWeight {k} (m : Fin 128) (w : Weight k) : Weight k := fun i => if (splitMask m).testBit i.val then ⟨k-(w i).val,by omega⟩ else w i
lemma xor_keep (m : Fin 128) (w : Weight 4) (t : IncTuple 4) : quarticKeep false (xorWeight m w) (reord (xorPerm m) t) ↔ quarticKeep false w t := by
  simp only [quarticKeep,notDeleted,true_or,true_and,xor_mass]
  have hb (i : Fin 8) : mass t i ≤ 4 := by calc
    _ ≤ ∑ _j : Fin 4, 1 := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    _ = _ := by simp
  apply forall_congr'; intro i; unfold xorWeight; have := hb i; have := (w i).isLt; cases (splitMask m).testBit i.val <;> simp; omega
lemma quartic_rank_filtered (d : Bool) (w : Weight 4) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = Module.finrank ℂ ((splitIdeal 4).map (rowFilter (quarticKeep d w))) := by
  rw [← quarticBlock_rank,Matrix.rank_eq_finrank_span_cols,projected_columns 2]; rfl
lemma quartic_xor_rank (m : Fin 128) (w : Weight 4) : ((quarticBlockZ false (xorWeight m w)).map (Int.cast : ℤ → ℂ)).rank = ((quarticBlockZ false w).map (Int.cast : ℤ → ℂ)).rank := by
  rw [quartic_rank_filtered,quartic_rank_filtered]; apply monomial_filtered_rank (xorChange m) (xorPerm m) (fun _ => 1) _ (xor_splitIdeal_two m) _ _ (xor_keep m w)
  intro i; rw [one_smul]; exact xorChange_basis m i
end
end E8So16InstantonComplex
