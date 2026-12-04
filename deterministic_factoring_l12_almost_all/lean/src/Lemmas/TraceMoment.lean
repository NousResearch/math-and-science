import Mathlib
namespace V7
noncomputable def traceZ (p : ℕ) [Fact p.Prime] (A B : ZMod p) : ℤ := - ∑ x : ZMod p, quadraticChar (ZMod p) (x^3+A*x+B)
theorem traceMoment (p : ℕ) [Fact p.Prime] (hp : 2 < p) : (∑ A : ZMod p, ∑ B : ZMod p, (traceZ p A B)^2) = (p : ℤ)^2*(p-1 : ℤ) := by
  classical
  let c (A B x : ZMod p) : ℤ := quadraticChar (ZMod p) (x^3 + A*x + B)
  have hzero : (∑ t : ZMod p, quadraticChar (ZMod p) t) = 0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hsquare (t : ZMod p) : quadraticChar (ZMod p) t ^ 2 = 1 - (if (0 : ZMod p) = t then 1 else 0) := by
    by_cases h : t = 0
    · subst t; simp
    · simp only [quadraticChar_sq_one h, ite_eq_right (Ne.symm h), sub_zero]
  have hdiag : (∑ t : ZMod p, quadraticChar (ZMod p) t ^ 2) = (p : ℤ) - 1 := by
    simp only [hsquare, Finset.sum_sub_distrib]
    simp [ZMod.card]
  have kernel (x y : ZMod p) : (∑ A, ∑ B, c A B x * c A B y) = if x = y then (p : ℤ)*((p : ℤ)-1) else 0 := by
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have hB (A : ZMod p) : (∑ B, c A B x * c A B x) = (p : ℤ)-1 := by
        exact (Equiv.sum_comp (Equiv.addLeft (x^3 + A*x)) (fun t => quadraticChar (ZMod p) t * quadraticChar (ZMod p) t)).trans (by simpa only [sq] using hdiag)
      simp [hB, ZMod.card]
      ring
    · rw [ite_eq_right hxy]
      -- At distinct inputs the two cubic values determine A and B uniquely.
      let e : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) := {
        toFun := fun ab => (x^3+ab.1*x+ab.2, y^3+ab.1*y+ab.2)
        invFun := fun uv => let a := (uv.1-uv.2-(x^3-y^3))/(x-y); (a, uv.1-x^3-a*x)
        left_inv := by
          intro ab; apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hxy] <;> ring
        right_inv := by
          intro uv; apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hxy] <;> ring }
      have he : (∑ ab : ZMod p × ZMod p, c ab.1 ab.2 x * c ab.1 ab.2 y) = ∑ uv : ZMod p × ZMod p, quadraticChar (ZMod p) uv.1 * quadraticChar (ZMod p) uv.2 :=
        e.sum_comp (fun uv => quadraticChar (ZMod p) uv.1 * quadraticChar (ZMod p) uv.2)
      simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero] using he
  have expand (A B : ZMod p) : (traceZ p A B)^2 = ∑ x, ∑ y, c A B x * c A B y := by
    rw [traceZ, neg_sq, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, c]
  have swap (f : ZMod p → ZMod p → ZMod p → ZMod p → ℤ) :
      (∑ A, ∑ B, ∑ x, ∑ y, f A B x y) = ∑ x, ∑ y, ∑ A, ∑ B, f A B x y := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := (Finset.univ : Finset (ZMod p × ZMod p))) (t := (Finset.univ : Finset (ZMod p × ZMod p))) (f := fun ab xy => f ab.1 ab.2 xy.1 xy.2))
  simp_rw [expand]
  rw [swap]
  simp_rw [kernel]
  simp [ZMod.card]
  ring
end V7
