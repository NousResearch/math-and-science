import Mathlib
theorem V7.restoringDigit (b q r bit : ℕ) (_hb : 0 < b) (hr : r < b) (hd : bit ≤ 1) : let z := 2*r+bit; let e := if b ≤ z then 1 else 0; let v := if b ≤ z then z-b else z; 2*(q*b+r)+bit = (2*q+e)*b+v ∧ v < b := by
  dsimp only
  by_cases h : b ≤ 2*r+bit
  · simp only [ite_eq_left h, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  · simp only [ite_eq_right h, Nat.add_zero, Nat.mul_add, Nat.mul_assoc]
    omega
