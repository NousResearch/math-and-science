import Lemmas.SingleBudget
open scoped Classical
noncomputable section

theorem icoIntSplitRich {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) : icoInt G c Finset.univ ≤ (∑ i, icoInt G c (icoPart c i \ R)) + R.card*n := by
  let P i := icoPart c i \ R
  let F (i j : Fin n) : ℝ := if c j = c i ∧ G.Adj i j then 1 else 0
  let D v := ∑ w ∈ P (c v), F v w
  let E v := ∑ w, F v w
  let B := Finset.univ \ R
  have deg (T : Finset (Fin n)) : 2*icoInt G c T = ∑ v ∈ T, ∑ w ∈ T, F v w := by simp [icoInt,F,Finset.sum_boole]; ring
  have low (v : Fin n) : E v ≤ D v + R.card := by
    have e : (∑ w ∈ B, F v w) = D v := by
      change _ = ∑ w ∈ P (c v), F v w
      have eq : P (c v) = B.filter (fun w => c w=c v) := by ext w; simp [P,B,icoPart]; tauto
      rw [eq,Finset.sum_filter]; apply Finset.sum_congr rfl; intro w _; by_cases h : c w = c v <;> simp [h,F]
    have s := Finset.sum_sdiff (f:=F v) (Finset.subset_univ R)
    have small : (∑ w ∈ R, F v w) ≤ R.card := by calc _ ≤ ∑ _ ∈ R, (1:ℝ) := Finset.sum_le_sum fun w _ => by dsimp [F]; split_ifs <;> norm_num
                                                     _ = _ := by simp
    change (∑ w ∈ B, F v w) + _ = E v at s; linarith
  have top (v : Fin n) : E v ≤ n := by calc _ ≤ ∑ _w : Fin n, (1:ℝ) := Finset.sum_le_sum fun w _ => by dsimp [F]; split_ifs <;> norm_num
                                        _ = _ := by simp
  have part (i : Fin 3) : (∑ v ∈ B.filter (fun w => c w=i), D v) = 2*icoInt G c (P i) := by
    rw [deg]; have eq : B.filter (fun w => c w=i) = P i := by ext w; simp [P,B,icoPart]; tauto
    rw [eq]; apply Finset.sum_congr rfl; intro v hv; have cv : c v = i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; simp [D,cv]
  have sumD : (∑ v ∈ B, D v) = 2*∑ i, icoInt G c (P i) := by rw [← Finset.sum_fiberwise B c D]; simp_rw [part,← Finset.mul_sum]
  have L := Finset.sum_le_sum (s:=B) fun v _ => low v
  have H := Finset.sum_le_sum (s:=R) fun v _ => top v
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,sumD] at L
  simp only [Finset.sum_const,nsmul_eq_mul] at H
  have sp := Finset.sum_sdiff (f:=E) (Finset.subset_univ R)
  change (∑ v ∈ B, E v) + (∑ v ∈ R, E v) = _ at sp
  have ub : (B.card:ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ B : B.card ≤ n)
  have total : 2*icoInt G c Finset.univ = ∑ v, E v := deg Finset.univ
  change _ ≤ (∑ i, icoInt G c (P i)) + _
  nlinarith only [sp,L,H,total,mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg R.card)]
