import Lemmas.StackGuardSearch
namespace V7.SL.Init
lemma size_self_le (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
lemma size_prod (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
lemma size_sum (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  apply Nat.size_le.mpr
  have hx : x < 2 ^ max x.size y.size := (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have hy : y < 2 ^ max x.size y.size := (Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  rw [pow_succ]; omega
lemma size_power (x k : ℕ) : (x^k).size ≤ k*x.size+1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.succ_mul]; grw [size_prod,ih];omega
lemma innerRoot_le (n : ℕ) : (n*n.size).sqrt ≤ n := (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left n (size_self_le n))).trans_eq (Nat.sqrt_eq n)
lemma argWidth (n : ℕ) : (n*n.size).size ≤ 2*n := by have := size_prod n n.size;have := size_self_le n;have := size_self_le n.size;omega
lemma cutoffWidth (D N : ℕ) : (V7.cutoff D N).size ≤ D*N.size+1 := by rw [V7.cutoff,Nat.size_pow];gcongr;exact innerRoot_le _
lemma sqrtRoundWidth (x l h : ℕ) (hl:l≤x+1) (hh:h≤x+1) : let m := (l+h)/2; m ≤ x+1 ∧ (l+h).size ≤ x.size+2 ∧ (m*m).size ≤ 2*(x.size+1) := by
  have hm : (l+h)/2 ≤ x+1 := by omega
  have hw : (x+1).size ≤ x.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have hx := Nat.lt_size_self x
    have hp : 0<2^x.size := by positivity
    omega
  have h1 := (Nat.size_le_size hl).trans hw
  have h2 := (Nat.size_le_size hh).trans hw
  have h3 := (Nat.size_le_size hm).trans hw
  have h4 := size_sum l h
  have h5 := size_prod ((l+h)/2) ((l+h)/2)
  dsimp only;omega
end V7.SL.Init
