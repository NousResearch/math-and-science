import Lemmas.SWBase
private noncomputable def nom (q : ℝ) (L t : ℕ) := q^t+q^(L-t)
private theorem rawK {L : ℕ} (i j : Fin L) (q : ℝ) : nom q L (swCirc L i.val j.val) = nom q L (i-j).val := by
  have hi := i.isLt; have hj := j.isLt
  unfold swCirc nom
  have hf (a b : ℕ) (hab : a+b = L) : q^(min a b) + q^(L-min a b) = q^a+q^b := by
    rcases le_total a b with hh|hh
    · rw [min_eq_left hh,show L-a=b by omega]
    · rw [min_eq_right hh,show L-b=a by omega,add_comm]
  rw [hf _ _ (by omega)]
  by_cases h : j ≤ i
  · rw [Fin.sub_val_of_le h]
    have h' : j.val ≤ i.val := h
    rw [Nat.sub_eq_zero_of_le h',add_zero]
  · have h' : i.val < j.val := by simpa using lt_of_not_ge h
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega),Nat.sub_eq_zero_of_le h'.le,zero_add,
      show L - (j.val-i.val) = L-j.val+i.val by omega,
      show L - (L-j.val+i.val) = j.val-i.val by omega,add_comm]
private theorem nomRec {N : ℕ} (hN : 2 ≤ N) (d : Fin (N+1)) (q : ℝ) (hq : 2*q*q=1) : 3*q*nom q (N+1) d.val - nom q (N+1) (d+1).val - nom q (N+1) (d-1).val = if d=0 then q*(1-q^(N+1)) else 0 := by
  have step (t : ℕ) : 3*q*q^(t+1) = q^t+q^(t+2) := by simp only [pow_succ]; linear_combination (q^t)*hq
  by_cases hd : d=0
  · subst d
    simp [nom,show N+1-N=1 by omega, show 1%(N+1)=1 from Nat.mod_eq_of_lt (by omega),pow_succ]
    linear_combination (2*q^N)*hq
  · have hd' : d.val ≠ 0 := by intro e; exact hd (Fin.ext e)
    have hi := d.isLt
    have hplus : nom q (N+1) (d+1).val = nom q (N+1) (d.val+1) := by
      rw [Fin.val_add_one]; split_ifs with he
      · subst d; simp [nom,add_comm]
      · rfl
    rw [hplus,Fin.coe_sub_one,ite_eq_right hd,ite_eq_right hd]
    unfold nom
    have r := step (d.val-1); have s := step (N-d.val)
    rw [show d.val-1+1=d.val by omega, show d.val-1+2=d.val+1 by omega] at r
    rw [show N-d.val+1=N+1-d.val by omega,show N-d.val+2=N+1-(d.val-1) by omega] at s
    rw [show N+1-(d.val+1) = N-d.val by omega]
    linarith
theorem swGreenCycle {L : ℕ} (hL : 3 ≤ L) (i j : Fin L) : 3/Real.sqrt 2 * swKernel L i.val j.val - swKernel L ((finRotate L) i).val j.val - swKernel L ((finRotate L).symm i).val j.val = if i=j then 1/Real.sqrt 2 else 0 := by
  cases L with
  | zero => omega
  | succ N =>
    let q : ℝ := 1/Real.sqrt 2
    have hq : 2*q*q = 1 := by dsimp [q]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hq' : 0 < q := by dsimp [q]; positivity
    have hq1 : q < 1 := by nlinarith
    have hden : 1-q^(N+1) ≠ 0 := by have := pow_lt_one₀ hq'.le hq1 (by omega : N+1 ≠ 0); linarith
    have K (a : Fin (N+1)) : swKernel (N+1) a.val j.val = nom q (N+1) (a-j).val/(1-q^(N+1)) := by
      change nom q _ _ / _ = _; rw [rawK a j q]
    rw [K,K,K,finRotate_apply,finRotate_symm_apply,show i+1-j=(i-j)+1 by abel,show i-1-j=(i-j)-1 by abel]
    rw [show 3/Real.sqrt 2 = 3*q by dsimp [q]; ring]
    have hr := nomRec (by omega : 2 ≤ N) (i-j) q hq
    change _ = if i=j then q else 0
    by_cases he : i=j <;> simp only [sub_eq_zero,he,ite_true,ite_false] at hr ⊢ <;> field_simp [hden] <;> linarith
