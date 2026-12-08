import Mathlib
theorem sb_orthogonal_energy {A U : Type} [Fintype A] [Fintype U] [DecidableEq A] (g : A → U → ℝ) (N c : A → ℝ) (hg : ∀ a b, (∑ u, g a u * g b u) = if a=b then N a else 0) : (∑ u, (∑ a, c a*g a u)^2) = ∑ a, (c a)^2*N a := by
  have he (u) : (∑ a, c a*g a u)^2 = ∑ a, ∑ b, (c a*c b)*(g a u*g b u) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  simp_rw [he]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hg]; simp [mul_ite, pow_two]
