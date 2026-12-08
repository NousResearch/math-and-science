import Lemmas.CubicOrbitTable
namespace E8So16InstantonComplex
open private keepC filtRank from Lemmas.CubicOrbit
noncomputable section
private lemma xorK {k} (m : Fin 128) (w : Weight k) (t : IncTuple k) : keepC false (xorWeight m w) (reord (xorPerm m) t) ↔ keepC false w t := by
  simp only [keepC,notDeleted,true_or,true_and,xor_mass]
  have hb (i : Fin 8) : mass t i ≤ k := by calc
    _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    _ = _ := by simp
  apply forall_congr'; intro i; unfold xorWeight; have := hb i; have := (w i).isLt; cases (splitMask m).testBit i.val <;> simp; omega
lemma block_xor_rank (n : ℕ) (m : Fin 128) (w : Weight (n+2)) : (blockMatrix n false (xorWeight m w)).rank = (blockMatrix n false w).rank := by
  rw [filtRank,filtRank]; apply monomial_filtered_rank (xorChange m) (xorPerm m) (fun _ => 1) _ (xor_splitIdeal_two m) _ _ (xorK m w); intro i; rw [one_smul]; exact xorChange_basis m i
private lemma del_rank_sat {k} (w : Weight (k+1)) (i : Fin 8) (hw : (w i).val = k+1) (t : IncTuple (k+1)) : keepC true w t ↔ keepC false w t := by
  simp only [keepC,notDeleted,Bool.true_eq_false,false_or,true_or,true_and]
  apply and_iff_right_of_imp; intro h j hj
  have hmass := (h i).trans hw
  have he := Fin.sum_univ_succAbove (fun l : Fin (k+1) => qbit (t.val l) i) j
  have H : ∀ b : Fin 8, qbit 0 b = 0 := by decide +kernel
  have bound : (∑ l, qbit (t.val (j.succAbove l)) i) ≤ k := by
    calc _ ≤ ∑ _l : Fin k, 1 := Finset.sum_le_sum (fun l _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
         _ = _ := by simp
  rw [hj,H,zero_add] at he; change (∑ l, qbit (t.val l) i) = k+1 at hmass; omega
lemma block_deleted_saturated (n : ℕ) (w : Weight (n+2)) (i : Fin 8) (h : (w i).val = n+2) : (blockMatrix n true w).rank = (blockMatrix n false w).rank := by
  rw [filtRank,filtRank]; have hh : keepC true w = keepC false w := funext (fun t => propext (del_rank_sat w i h t)); rw [hh]
def c3Base (j : Fin 24) : Fin 24 := if (c3Cases j).full=35 then 1 else if (c3Cases j).full=7 then 13 else 20
private def c3Mask : Fin 24 → ℕ := ![3,0,3,15,3,15,63,15,63,255,63,255,255,0,5,6,29,30,125,126,0,12,60,252]
private theorem mask_exact : ∀ j, splitMask (unmask (c3Mask j)) = c3Mask j := by decide +kernel
private lemma c3_mask_ok (j : Fin 24) : c3Count (c3Cases j).w = c3Count (xorWeight (unmask (c3Mask j)) (c3Cases (c3Base j)).w) := by
  unfold xorWeight; rw [mask_exact]; revert j; decide +kernel
theorem c3_full_base (j : Fin 24) : (blockMatrix 1 false (c3Cases j).w).rank = (blockMatrix 1 false (c3Cases (c3Base j)).w).rank := (c3_match (c3_mask_ok j) false).trans (block_xor_rank 1 _ _)
end
end E8So16InstantonComplex
