import Mathlib
theorem srPackingArithmetic {t q : ℕ} (hq : 2 ≤ q) (ht : 4 ≤ t) (h : (t-1)*(q+1) ≤ q^2+1) : t ≤ q := by
  by_contra! hbad
  have h' : q * (q+1) ≤ (t-1)*(q+1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
