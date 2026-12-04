import Mathlib
namespace V7
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem shiftCorr (ho : ringChar F ≠ 2) (c d : F) : (∑ x : F, quadraticChar F (x+c)*quadraticChar F (x+d)) = (if c=d then (Fintype.card F : ℤ) else 0)-1 := by
  classical
  by_cases he : c=d
  · subst d
    have H (x : F) : quadraticChar F (x+c)*quadraticChar F (x+c) = 1 - (if x = -c then 1 else 0) := by
      by_cases hx : x = -c
      · simp [hx]
      · simpa [hx, sq] using quadraticChar_sq_one (show x+c ≠ 0 from fun e => hx (eq_neg_of_add_eq_zero_left e))
    simp only [H, Finset.sum_sub_distrib]; simp
  · let e := (((Equiv.addRight d).trans (Equiv.inv F)).trans (Equiv.mulLeft₀ (c-d) (sub_ne_zero.mpr he))).trans (Equiv.addRight 1)
    have heval (x : F) : e x = (c-d)*(x+d)⁻¹ + 1 := rfl
    have H (x : F) : quadraticChar F (x+c)*quadraticChar F (x+d) = quadraticChar F (e x) - (if x = -d then 1 else 0) := by
      by_cases hx : x = -d
      · simp [hx, heval]
      · have hxd : x+d ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
        have hprod : x+c = e x * (x+d) := by rw [heval]; field_simp; ring
        rw [ite_eq_right hx, sub_zero, hprod, map_mul, mul_assoc, ← sq, quadraticChar_sq_one hxd, mul_one]
    simp only [H, Finset.sum_sub_distrib, e.sum_comp (quadraticChar F), quadraticChar_sum_zero ho]; simp [he]
end V7
