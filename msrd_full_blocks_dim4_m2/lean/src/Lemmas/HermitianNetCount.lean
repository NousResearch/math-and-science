import Mathlib
theorem srNetIdentity (q n₀ n₁ n₂ n₃ Z : ℤ) (hq : 2 ≤ q) (hplane : n₀+n₁+n₂+n₃=q^2+q+1) (hinc : n₀*(q^4+q^2+1)+n₁*(q^2+1)+n₂*(q^3+q^2+1)+n₃*(q^3+1) = Z*(q^2+q+1)+(q^4+q^2+1-Z)*(q+1)) : Z = n₂-(q-1)*n₁+(q^2-q+1)*n₀ := by
  have h : q^2*(Z-(n₂-(q-1)*n₁+(q^2-q+1)*n₀)) = 0 := by linear_combination (q^3+1)*hplane-hinc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by omega)))
