import Lemmas.CubicOrbitTable
namespace E8So16InstantonComplex
private def paths : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
| 0,a,b,c,d => if a+b+c+d=0 then 1 else 0
| n+1,a,b,c,d => (if a=0 then 0 else paths n (a-1) b c d) + (if b=0 then 0 else paths n a (b-1) c d) + (if c=0 then 0 else paths n a b (c-1) d) + (if d=0 then 0 else paths n a b c (d-1))
private lemma extC {n} (x : Fin 4) (w : Fin n → Fin 4) (f : Fin 4 → ℕ) : c3Count (Fin.cons x w) = f ↔ f x ≠ 0 ∧ c3Count w = (fun v => f v - if x=v then 1 else 0) := by
  have hs (v : Fin 4) : c3Count (Fin.cons x w) v = (if x=v then 1 else 0) + c3Count w v := by simp only [c3Count,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro rfl; constructor
    · rw [hs]; simp
    · funext v; rw [hs]; omega
  · rintro ⟨hn,h⟩; funext v; rw [hs,congrFun h v]; by_cases hv : x=v
    · subst v; simp; omega
    · simp [hv]
private lemma countC (n : ℕ) (f : Fin 4 → ℕ) : (∑ w : Fin n → Fin 4, if c3Count w=f then 1 else 0) = paths n (f 0) (f 1) (f 2) (f 3) := by
  induction n generalizing f with
  | zero =>
    have hh (w : Fin 0 → Fin 4) : c3Count w = 0 := by funext v; simp [c3Count]
    have hz : (0 : Fin 4 → ℕ) = f ↔ f 0+f 1+f 2+f 3=0 := by
      constructor
      · rintro rfl; rfl
      · intro H; funext v; fin_cases v
        · change 0 = f 0; omega
        · change 0 = f 1; omega
        · change 0 = f 2; omega
        · change 0 = f 3; omega
    simp [hh,paths,hz]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp,Fintype.sum_prod_type]
    have coef (x : Fin 4) : (∑ w : Fin n → Fin 4, if c3Count (Fin.cons x w)=f then 1 else 0) = if f x=0 then 0 else let p := fun v => f v - if x=v then 1 else 0; paths n (p 0) (p 1) (p 2) (p 3) := by simp_rw [extC]; by_cases hx : f x = 0 <;> simp [hx,ih]
    change (∑ x, ∑ w : Fin n → Fin 4, if c3Count (Fin.cons x w)=f then 1 else 0) = _
    simp only [coef,Fin.sum_univ_four,paths]; norm_num
set_option maxHeartbeats 1500000 in
private theorem c3_ways : ∀ j : Fin 24, let f := c3Count (c3Cases j).w; paths 8 (f 0) (f 1) (f 2) (f 3) = (c3Cases j).mult := by decide +kernel
lemma c3_fiber_count (j : Fin 24) : (∑ w : Weight 3, if c3Count w=c3Count (c3Cases j).w then 1 else 0) = (c3Cases j).mult := (countC 8 _).trans (c3_ways j)
theorem cubic_weighted_ranks (d : Bool) : blockTotal 3 d = ∑ j : Fin 24, (c3Cases j).mult * (blockMatrix 1 d (c3Cases j).w).rank := by
  classical
  let r (w : Weight 3) := (blockMatrix 1 d w).rank
  let s (j : Fin 24) := (c3Cases j).w
  have decomp (w : Weight 3) : r w = ∑ j, (if c3Count w = c3Count (s j) then 1 else 0) * r (s j) := by
    by_cases hw : c3Admissible w
    · obtain ⟨j,hj⟩ := c3_cases_complete w hw
      rw [Finset.sum_eq_single j,ite_eq_left hj,one_mul]; exact c3_match hj d
      · intro k _ hkj; have hk : c3Count w ≠ c3Count (s k) := fun h => hkj (c3_nodup _ _ (h.symm.trans hj)); rw [ite_eq_right hk,zero_mul]
      · simp
    · have hnot (j) : c3Count w ≠ c3Count (s j) := by intro hh; apply hw; have hh' := c3_cases_adm j; unfold c3Admissible at *; rw [hh]; exact hh'
      simp only [ite_eq_right (hnot _),zero_mul,Finset.sum_const_zero]; exact cubic_rank_outside _ _ hw
  calc
    _ = ∑ w : Weight 3, r w := blockTotal_matrix 1 d
    _ = ∑ w : Weight 3, ∑ j, (if c3Count w = c3Count (s j) then 1 else 0) * r (s j) := Finset.sum_congr rfl (fun w _ => decomp w)
    _ = ∑ j, ∑ w : Weight 3, (if c3Count w = c3Count (s j) then 1 else 0) * r (s j) := Finset.sum_comm
    _ = _ := by apply Finset.sum_congr rfl; intro j _; rw [←Finset.sum_mul]; exact congrArg (· * r (s j)) (c3_fiber_count j)
lemma cubic_expected_totals : (∑ j : Fin 24, (c3Cases j).mult * (c3Cases j).value false) = 15232 ∧ (∑ j : Fin 24, (c3Cases j).mult * (c3Cases j).value true) = 15112 := by decide +kernel
theorem cubic_totals_of_reps (h : ∀ (d : Bool) (j : Fin 24), (blockMatrix 1 d (c3Cases j).w).rank = (c3Cases j).value d) : blockTotal 3 false = 15232 ∧ blockTotal 3 true = 15112 := by
  have H (d) := (cubic_weighted_ranks d).trans (Finset.sum_congr rfl (fun j _ => congrArg ((c3Cases j).mult * ·) (h d j)))
  exact ⟨(H false).trans cubic_expected_totals.1, (H true).trans cubic_expected_totals.2⟩
end E8So16InstantonComplex
