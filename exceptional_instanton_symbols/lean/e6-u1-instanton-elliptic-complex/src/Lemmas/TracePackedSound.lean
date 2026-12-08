import Lemmas.TraceGradeBlocks
namespace E6InstantonComplex.TraceGr
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def rad (n : ℕ) (m : ℤ) := ((n:ℤ)+1)^2 * (m+1)^3 * 100000000 + 1
def powers {n : ℕ} (b : ℤ) (i : Fin n) : ℤ := b^i.val
private lemma injRow {b : ℤ} (hb : 0 < b) : ∀ {n : ℕ} (f : Fin n → ℤ), (∀ i, |f i| < b) → (∑ i, f i * b^i.val) = 0 → ∀ i, f i = 0 := by
  intro n; induction n with
  | zero => intro f _ _ i; exact i.elim0
  | succ n ih =>
    intro f hh hz; rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,←mul_assoc,←Finset.sum_mul] at hz
    have h0 : f 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(∑ i : Fin n, f i.succ*b^i.val),by linarith⟩ (hh 0)
    have ht : (∑ i : Fin n, f i.succ*b^i.val) = 0 := (mul_eq_zero.mp (by simpa only [h0,zero_add] using hz)).resolve_right hb.ne'
    exact Fin.cases h0 (ih _ (fun i => hh i.succ) ht)
private lemma boundMul {n} (A B : Mat n) (a b : ℤ) (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (ha0 : 0 ≤ a) (i j) : |(A*B) i j| ≤ n*a*b := by
  rw [Matrix.mul_apply]; calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, a*b := Finset.sum_le_sum (fun k _ => by rw [abs_mul]; exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ha0)
    _ = _ := by simp; ring
set_option maxHeartbeats 600000 in
theorem packedSound {n : ℕ} (a : Mat n) (m : ℤ) (hm : 0 ≤ m) (hh : ∀ i j, |a i j| ≤ m) (h : (poly a).mulVec (powers (rad n m)) = 0) : poly a = 0 := by
  have nn : (0:ℤ) ≤ n := by positivity
  have hs := boundMul a a m m hh hh hm
  have ht := boundMul (a*a) a (n*m*m) m hs hh (by positivity)
  ext i j; apply injRow (b := rad n m) (by unfold rad; positivity) (fun k => poly a i k) _ (congrFun h i) j
  intro k; change |((a*a*a) i k) - ((100*256:ℤ) * ((a*a) i k) - (900*256^2:ℤ) * a i k)| < _
  have t := abs_le.mp (ht i k); have s := abs_le.mp (hs i k); have r := abs_le.mp (hh i k)
  unfold rad; apply abs_lt.mpr; constructor <;> nlinarith only [t.1,t.2,s.1,s.2,r.1,r.2,nn,hm,mul_nonneg nn hm,sq_nonneg (n:ℤ),sq_nonneg m,mul_nonneg nn (sq_nonneg m),mul_nonneg (sq_nonneg (n:ℤ)) hm,mul_nonneg (sq_nonneg (n:ℤ)) (sq_nonneg m),mul_nonneg (sq_nonneg m) hm,mul_nonneg nn (mul_nonneg (sq_nonneg m) hm),mul_nonneg (sq_nonneg (n:ℤ)) (mul_nonneg (sq_nonneg m) hm)]
end E6InstantonComplex.TraceGr
